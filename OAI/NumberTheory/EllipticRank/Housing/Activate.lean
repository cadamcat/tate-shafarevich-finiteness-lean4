-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Housing.Cert
public import OAI.NumberTheory.EllipticRank.Housing.Weight

@[expose] public section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

open OAI.NumberTheory.EllipticRank Wind Apex ACT

variable {e : Env} {S : Stock e.d}

namespace Panel

/-- Contribution per ACT input box, with vertical width omitted. -/
def value (A : Panel e S) :=
  dens (Axis e.d) (Frame.radius e A.z) * ∏ i, A.width (some i)

theorem prod_width (A : Panel e S) :
    ∏ i, A.width (some i) =
      (1 - e.s^4)^(e.d+6) * ((∏ i, A.w i) * e.eps^6) := by
  simp [Axis, Fintype.prod_sum_type, width, Tag, Finset.prod_mul_distrib, mul_pow, pow_add]
  ring

set_option maxHeartbeats 4000000 in
/-- Even with trimming, nearly enough to cover these slots. -/
theorem Valid.load {P : Piece S} {A : Panel e S} (ha : A.Valid P) (v : e.Valid)
    (i : A.I) (j : A.J) :
    Up (e.s^2) (e.factor * S.weight (A.X i j)) A.value := by
  have hw := (ha.room i j).mul_left v.factor_pos.le
  rw [payload, factor_eq] at hw
  unfold value; rw [prod_width]
  have hd := (Frame.dens v (ha.z_pos v).le).down
  have hs : Close (2 * e.s^4) (1 - e.s^4) 1 := by
    apply Close.of_unit (by (set_option backward.isDefEq.respectTransparency false in
                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                             let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                             let q5 := RankCircuits.Cash.Proof.pre e.s 4 RankCircuits.Cash.Proof.eps
                             let q6 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q5
                             let q7 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q6) 1 RankCircuits.Cash.Proof.eps
                             let q8 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                             have q9 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q6
                             have q10 := @RankCircuits.Cash.L.linkOne ℝ q4 RankCircuits.Cash.L.Rules.realLaw
                             have q11 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q12 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q11 (@RankCircuits.Cash.Proof.azl ℝ q4 q6)
                             have q13 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl
                             have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q5) rfl
                             let q15 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                             have q16 := RankCircuits.Cash.L.posScaleD _ _ _ _ q13 q14 (@RankCircuits.Cash.L.topD ℝ q4 q15)
                             have q17 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl
                             have q18 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q19 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q20 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                             have q21 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q18 q19 q20
                             have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                             have q23 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q11 q22 q20
                             have q24 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 e.s)
                             have q25 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                             have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 1 1 q25) rfl
                             have q27 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q24 q26
                             have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 2 2 q25) rfl
                             have q29 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q27 q28
                             have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q5) rfl
                             have q31 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 2) q29 q30
                             have q32 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q18
                             have q33 := @RankCircuits.Cash.Proof.ajs ℝ q4 q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                             have q34 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q31 q32 q33
                             have q40 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                             have q41 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                             have q42 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q43 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                             have q44 := RankCircuits.Cash.L.log2Upper _ _ q41 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q42 q43)
                             have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q25 rfl
                             have q46 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                             have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q46 rfl
                             have q48 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q45 q47 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q49 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q40 q48 (RankCircuits.Cash.L.packD _ _ q44)
                             have q50 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                               (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q49
                             have q51 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨675428062414520841723, 0, 178569999999⟩) rfl
                             have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨675428062414520841723, 0, 178569999999⟩) (⟨675428062414520841723, 0, 178569999999⟩) q25 rfl
                             have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨675428062414520841723, 0, 178569999999⟩) (⟨0, 97443670285170, 17856⟩) q46 rfl
                             have q54 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q52 q53 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q55 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q50 q51 q54
                             let q57 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast e.d) 1 RankCircuits.Cash.Proof.eps
                             let q58 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q57
                             let q59 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q58) 1 RankCircuits.Cash.Proof.eps
                             let q60 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q59
                             let q61 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q60 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q62 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q58
                             have q63 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                             have q64 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨8, 0, 0⟩) rfl
                             have q65 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨125, 0, 0⟩) rfl
                             have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨125, 0, 0⟩) (⟨1000, 0, 0⟩) q25 rfl
                             have q67 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl
                             have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q25 rfl
                             have q69 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                             have q70 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q41 q41 q13 q13 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q25 rfl)
                               (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q41 q67 q13 q68 q69
                             have q71 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q72 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q70 q63 q64 q65 q66 q71
                             have q73 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1000, 0⟩) (⟨1000, 0, 0⟩) rfl
                             have q74 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps) q58 (RankCircuits.Cash.Proof.leaf
                               ⟨1000, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q58 q73 (@RankCircuits.Cash.Proof.azl ℝ q4 q58)
                             have q75 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1000, 0, 0⟩) rfl
                             have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) q25 rfl
                             have q77 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q75 q76 (RankCircuits.Cash.L.packD _ _ q17)
                             have q78 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999⟩) rfl
                             have q79 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast e.d)
                             have q80 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
                             have q81 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 1000) q80
                             have q82 := @RankCircuits.Cash.Proof.ajs ℝ q4 q58 (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps)
                             have q83 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q79 q81 q82
                             have q84 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q83 (And.left (Env.Valid.scales v))
                             have q85 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q86 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q73 q85 q20
                             have q87 := RankCircuits.Cash.L.negD _ _ 5 q86 (RankCircuits.Cash.L.packD _ _ q84)
                             have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) q25 rfl
                             have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q57) rfl
                             have q90 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q88 q89 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q91 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q78 q90 q87
                             have q92 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q57 (⟨0, 1, 999⟩) (⟨1, 0, 999⟩) rfl
                             have q93 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q18 q92 q20
                             have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) q25 rfl
                             have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q57) rfl
                             have q96 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps) q58
                             have q97 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q94 q95 q96
                             have q98 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q75 q97 (RankCircuits.Cash.L.negD _ _ _ q93 q91)
                             have q100 := fun (q56 : RankCircuits.Cash.L.D q61 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q62 q72 q74 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ q60 _ q60
                               (@RankCircuits.Cash.Proof.left1 ℝ _ q60 _ _ _ q60 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q60)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                               (@RankCircuits.Cash.Proof.azr ℝ _ q60)) _ _ _ _ (@RankCircuits.Cash.L.topD ℝ q4 q58) q77 q98 q56 rfl
                             have q101 := @RankCircuits.Cash.L.unpackD ℝ q4 q61 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q100)
                             have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨8, 0, 0⟩) (⟨0, 24, 0⟩) q46 rfl
                             have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q59) (@Eq.refl Bool true)
                             have q104 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                             have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) q104 rfl
                             let q106 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q59
                             have q107 := @RankCircuits.Cash.Proof.aj ℝ q4 q106 (RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q108 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q103 q105 q107
                             have q109 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q106 (RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 24, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q110 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q108 q102 q109
                             have q111 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q101 q64 q110
                             have q112 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨0, 97443670285170, 17856⟩) (⟨0, 24, 0⟩) (⟨0, 97443670713738, 17856⟩) rfl
                             have q113 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨675428062414520841723, 0, 178569999999⟩ RankCircuits.Cash.Proof.eps) q106
                             let q114 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨675428062414520841723, 0, 178569999999⟩ RankCircuits.Cash.Proof.eps) q106
                             have q115 := @RankCircuits.Cash.Proof.aj ℝ q4 q114 (RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q116 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q113 q115
                             have q117 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q114 (RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 97443670713738, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                               (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q118 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q116 q112 q117
                             have q119 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q55 q111 q118
                             have q120 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 35713⟩) rfl
                             have q121 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                             have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q121 rfl
                             have q123 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                             have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨35714, 0, 0⟩) (⟨1, 0, 0⟩) (⟨35714, 0, 0⟩) q123 rfl
                             have q125 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                             have q126 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨35714, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q127 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q125 q126
                             have q128 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q41 q63 q13 q65 q122 q124 q127 (@Eq.refl Bool true)
                             have q129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨35714, 0, 0⟩) (⟨1, 0, 35713⟩) (⟨1, 0, 0⟩) q104 rfl
                             have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 35713⟩) (⟨0, 124388, 17856⟩) q46 rfl
                             have q131 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q129 q130 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q132 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q120 q131 (RankCircuits.Cash.L.packD _ _ q128)
                             have q133 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 124388, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q132
                             have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) q104 rfl
                             have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 124388, 17856⟩) (⟨8, 0, 0⟩) (⟨0, 995104, 17856⟩) q46 rfl
                             have q136 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q134 q135 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q137 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q133 q64 q136
                             have q138 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl
                             have q139 := RankCircuits.Cash.Proof.preB (Nat.cast e.d) _ _ _ 1 1 q25
                             have q140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q139 rfl
                             have q141 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q59 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q142 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast e.d) 2 RankCircuits.Cash.Proof.eps
                             let q143 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q142
                             have q144 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q143
                             have q145 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q59 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q146 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q143) 1 RankCircuits.Cash.Proof.eps
                             let q147 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q146
                             have q148 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q145 (@RankCircuits.Cash.Proof.azl ℝ q4 q147)
                             have q149 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q62 q144 q140 q141 q148
                             have q150 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q146 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q151 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q145 q150 q20
                             have q152 := RankCircuits.Cash.L.negD _ _ 4 q151 (RankCircuits.Cash.L.packD _ _ q149)
                             have q153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q59) rfl
                             have q154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q146) rfl
                             let q155 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q146
                             have q156 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q153 q154 (@RankCircuits.Cash.Proof.aj ℝ q4 q60 q155)
                             have q157 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q138 q156 q152
                             have q158 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q60 q155) RankCircuits.Cash.Proof.Kind.eq q157
                             have q159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q59) rfl
                             have q160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q146) rfl
                             let q161 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q59
                             let q162 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q146
                             have q163 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q159 q160 (@RankCircuits.Cash.Proof.aj ℝ q4 q161 q162)
                             let q165 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q15) 1 RankCircuits.Cash.Proof.eps
                             let q166 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q165
                             let q167 := RankCircuits.Cash.Proof.node q8 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q166)
                             have q168 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q15
                             let q169 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q165
                             have q170 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q169
                             have q171 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q165 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q172 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q42 q171 q20
                             have q173 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q172 (@RankCircuits.Cash.Proof.azr ℝ q4 q8)
                             have q174 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q41 q168 q9 q30 q170 q173
                             let q177 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 2 RankCircuits.Cash.Proof.eps)
                             have q178 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q20
                             let q179 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 1 RankCircuits.Cash.Proof.eps)
                             have q180 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 e.s) q178 (@RankCircuits.Cash.Proof.azr ℝ q4 q179)
                             have q181 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q180 (And.left (And.right (Env.Valid.scales v)))
                             have q183 := fun (q176 : RankCircuits.Cash.L.D q177 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q26 1 1 _ (RankCircuits.Cash.L.packD _ _ q181) (RankCircuits.Cash.L.packD _ _ q181) q176 rfl
                             have q185 := fun (q175 : RankCircuits.Cash.L.D q15 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q28 _ _ _ (RankCircuits.Cash.L.refute _ _ q183) (RankCircuits.Cash.L.refute _ _ q183) q175 rfl
                             have q186 := @RankCircuits.Cash.L.weaken ℝ _ q15 1 3 rfl (RankCircuits.Cash.L.refute _ _ q185)
                             have q187 := RankCircuits.Cash.L.posScaleD _ _ _ _ q13 q14 q186
                             have q189 := fun (q164 : RankCircuits.Cash.L.D q167 3) => RankCircuits.Cash.L.orClash _ _ _ _ q174 q187 q164
                             have q190 := @RankCircuits.Cash.L.unpackD ℝ q4 q167 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q189)
                             have q191 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q7) (@Eq.refl Bool true)
                             have q192 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q46 rfl
                             have q193 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q165) rfl
                             have q194 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q192 q193 q170
                             let q195 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                             have q196 := @RankCircuits.Cash.Proof.aj ℝ q4 q195 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q169)
                             have q197 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q191 q194 q196
                             have q198 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q179
                             have q199 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q177
                             let q200 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q179) 1 RankCircuits.Cash.Proof.eps
                             have q201 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q200 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q202 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q200 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q203 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q177) 1 RankCircuits.Cash.Proof.eps
                             let q204 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q203
                             have q205 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q202 (@RankCircuits.Cash.Proof.azr ℝ q4 q204)
                             have q206 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q198 q199 q26 q201 q205
                             have q207 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q206)
                             have q208 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q203) (@Eq.refl Bool true)
                             have q209 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q200) (@Eq.refl Bool true)
                             let q210 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q203
                             let q211 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q200
                             have q212 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q208 q209 (@RankCircuits.Cash.Proof.aj ℝ q4 q210 q211)
                             have q213 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q190 q197) (RankCircuits.Cash.Proof.heqMul _ _ _ q207 q212) (@RankCircuits.Cash.Proof.both ℝ _ q195 _ q210 q211 _ _ _
                               (@RankCircuits.Cash.Proof.aj ℝ _ q195 q210) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q169 q211 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q211) (@RankCircuits.Cash.Proof.aj ℝ _ _ q169))
                               (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                             have q214 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q158 q163) q213 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
                               (@RankCircuits.Cash.Proof.left1 ℝ _ q161 q162 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q162 _) (@RankCircuits.Cash.Proof.aj ℝ _ q161 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                             let q215 := RankCircuits.Cash.Proof.node q195 q210
                             let q216 := RankCircuits.Cash.Proof.node q162 q215
                             have q217 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q216
                             let q218 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q216
                             have q219 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q217 (@RankCircuits.Cash.Proof.aj ℝ q4 q161 q218)
                             have q220 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨0, 995104, 17856⟩) (⟨1, 0, 0⟩) (⟨0, 977247, 17856⟩) rfl
                             have q221 := @RankCircuits.Cash.Proof.aj ℝ q4 q211 (RankCircuits.Cash.Proof.leaf ⟨0, 977247, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q222 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q220 q221
                             let q223 := RankCircuits.Cash.Proof.node q211 (RankCircuits.Cash.Proof.leaf ⟨0, 977247, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q224 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q222 (@RankCircuits.Cash.Proof.aj ℝ q4 q223 q169)
                             have q225 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q161 q218) (RankCircuits.Cash.Proof.node q223 q169)
                             have q226 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q219 q224 q225
                             have q227 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q137 q214 q226
                             have q228 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q59 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                             have q229 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨675428062414520841723, 0, 178569999999⟩ RankCircuits.Cash.Proof.eps)
                             have q230 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q228 q229
                             have q231 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                             have q232 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q216 (RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q216 q231 (@RankCircuits.Cash.Proof.azl ℝ q4 q216)
                             have q233 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨675428062414520841723, 0, 178569999999⟩ RankCircuits.Cash.Proof.eps) q216
                             have q234 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q230 q232 q233
                             have q235 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨0, 97443670713738, 17856⟩) (⟨0, 977247, 17856⟩) (⟨0, 97443671690985, 17856⟩) rfl
                             have q236 := @RankCircuits.Cash.Proof.aj ℝ q4 q211 (RankCircuits.Cash.Proof.leaf ⟨0, 97443671690985, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q237 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q235 q236
                             let q238 := RankCircuits.Cash.Proof.node q211 (RankCircuits.Cash.Proof.leaf ⟨0, 97443671690985, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q239 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q237 (@RankCircuits.Cash.Proof.aj ℝ q4 q238 q169)
                             let q240 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨675428062414520841723, 0, 178569999999⟩ RankCircuits.Cash.Proof.eps) q216
                             let q241 := RankCircuits.Cash.Proof.node q238 q169
                             have q242 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q234 q239 (@RankCircuits.Cash.Proof.aj ℝ q4 q240 q241)
                             have q243 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q119 q227 q242
                             let q245 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q200
                             let q246 := RankCircuits.Cash.Proof.pre e.s 1 q142
                             let q247 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q246
                             let q248 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q247) 1 RankCircuits.Cash.Proof.eps
                             let q249 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q248
                             let q250 := RankCircuits.Cash.Proof.node q147 (RankCircuits.Cash.Proof.node q245 q249)
                             have q251 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q247
                             have q252 := RankCircuits.Cash.Proof.preR e.s _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q142)
                             have q253 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q252 rfl
                             have q254 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q146 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q255 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q200 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             let q256 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q248
                             have q257 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q255 (@RankCircuits.Cash.Proof.azl ℝ q4 q256)
                             have q258 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q254 q257 (@RankCircuits.Cash.Proof.azl ℝ q4 q256)
                             have q259 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q144 q198 q251 q253 (@RankCircuits.Cash.Proof.aj ℝ q4 q147 q245) q258
                             have q263 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                             have q264 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q265 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q264 (@RankCircuits.Cash.Proof.azr ℝ q4 q60)
                             have q266 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q265 q263 (@RankCircuits.Cash.Proof.azr ℝ q4 q60)
                             have q268 := fun (q262 : RankCircuits.Cash.L.D q58 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q62 q72 q74 q266 _ _ _ _ q262 q77 q98 (@RankCircuits.Cash.L.topD ℝ q4 q61)
                               (@Eq.refl Bool true)
                             have q270 := fun (q261 : RankCircuits.Cash.L.D q143 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q140 _ _ _ (RankCircuits.Cash.L.refute _ _ q268) (RankCircuits.Cash.L.refute _ _ q268) q261 rfl
                             have q272 := fun (q260 : RankCircuits.Cash.L.D q247 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q253 _ 1 _ (RankCircuits.Cash.L.refute _ _ q270) (RankCircuits.Cash.L.packD _ _ q181) q260 rfl
                             have q273 := @RankCircuits.Cash.L.weaken ℝ _ q247 1 3 rfl (RankCircuits.Cash.L.refute _ _ q272)
                             have q274 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q200 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q275 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q248 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q276 := @RankCircuits.Cash.Proof.both ℝ _ q245 q249 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q200) q256 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q274 q275 q20
                             have q277 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q150 q276 q20
                             have q279 := fun (q244 : RankCircuits.Cash.L.D q250 3) => RankCircuits.Cash.L.orClash _ _ _ _ q259 q273 (RankCircuits.Cash.L.negD _ _ _ q277 q244)
                             have q280 := @RankCircuits.Cash.L.unpackD ℝ q4 q250 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q279)
                             have q281 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q146) rfl
                             have q282 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q200) rfl
                             have q283 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q248) rfl
                             let q284 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q200
                             let q285 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q248
                             have q286 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q282 q283 (@RankCircuits.Cash.Proof.aj ℝ q4 q284 q285)
                             let q287 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q146
                             have q288 := @RankCircuits.Cash.Proof.aj ℝ q4 q287 (RankCircuits.Cash.Proof.node q284 q285)
                             have q289 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q281 q286 q288
                             have q290 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                             have q291 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                             have q292 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q293 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q291 q292
                             have q294 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q41 q293)
                             have q295 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q296 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q291 q295 q20
                             have q297 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q25 rfl
                             have q298 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q46 rfl
                             have q299 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q297 q298 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q300 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q290 q299 (RankCircuits.Cash.L.negD _ _ 1 q296 q294)
                             have q301 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                             have q302 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q18 q301 q20
                             have q303 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                               (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                               (RankCircuits.Cash.L.negD _ _ _ q302 q300)
                             have q304 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨675428062414520841723, 0, 178569999999⟩) (⟨0, 675428062414520841723, 178569999999⟩) q25 rfl
                             have q305 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨675428062414520841723, 0, 178569999999⟩) (⟨97443671690985, 0, 17856⟩) q46 rfl
                             have q306 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q304 q305 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q307 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q303 q51 q306
                             have q308 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q280 q289) q307 (@RankCircuits.Cash.Proof.both ℝ _ q287 _ _ _ _ _ _
                               (@RankCircuits.Cash.Proof.ajs ℝ _ q287 _) (@RankCircuits.Cash.Proof.left0 ℝ _ q284 q285 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q284 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q285))
                               (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                             have q309 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q203 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q310 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q203 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q311 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q203
                             have q312 := @RankCircuits.Cash.Proof.left0 ℝ _ q210 q169 q311 RankCircuits.Cash.Proof.z q169 q310 (@RankCircuits.Cash.Proof.azl ℝ q4 q169)
                             have q313 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q199 q168 q28 q309 q312
                             have q314 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q165 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q315 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q310 q314 q20
                             have q316 := RankCircuits.Cash.L.negD _ _ 4 q315 (RankCircuits.Cash.L.packD _ _ q313)
                             have q317 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q203) rfl
                             have q318 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q165) rfl
                             let q319 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q165
                             have q320 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q317 q318 (@RankCircuits.Cash.Proof.aj ℝ q4 q204 q319)
                             have q321 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q138 q320 q316
                             have q322 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q204 q319) RankCircuits.Cash.Proof.Kind.eq q321
                             have q323 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q203) rfl
                             have q324 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q165) rfl
                             have q325 := @RankCircuits.Cash.Proof.mulL ℝ _ q204 q319 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q311 q166 (RankCircuits.Cash.Proof.node q311 q166) q323 q324
                               (@RankCircuits.Cash.Proof.aj ℝ q4 q311 q166)
                             have q326 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q248 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q328 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q11 (@RankCircuits.Cash.Proof.azl ℝ q4 q247)
                             have q329 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                             have q330 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q79) q140
                             have q331 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q330 (@RankCircuits.Cash.Proof.normAtom ℝ q4 e.s) q253
                             have q332 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q246 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             let q333 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q246
                             have q334 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Nat.cast e.d ^ 2 * e.s) q247 q333 q331 q332
                             have q335 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q333
                             have q336 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q334 q335
                             have q337 := And.left (And.right (And.right (Env.Valid.scales v)))
                             have q338 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q336 q337
                             have q339 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q246 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q340 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q333 (RankCircuits.Cash.Proof.leaf
                               ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q247 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q18 q339 q20
                             have q341 := RankCircuits.Cash.L.negD _ _ 5 q340 (RankCircuits.Cash.L.packD _ _ q338)
                             have q343 := fun (q327 : RankCircuits.Cash.L.D q256 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q251 q10 q328 (@RankCircuits.Cash.Proof.azr ℝ q4 q256) _ _ 6 _
                               (RankCircuits.Cash.L.refute _ _ q272) q329 q341 q327 rfl
                             have q344 := RankCircuits.Cash.L.negD _ _ _ q326 (RankCircuits.Cash.L.refute _ _ q343)
                             have q345 := @RankCircuits.Cash.L.unpackD ℝ q4 q249 RankCircuits.Cash.Proof.Kind.ge q344
                             have q346 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q248) rfl
                             have q347 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q345 q67 q346
                             have q348 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q322 q325) q347 (@RankCircuits.Cash.Proof.left1 ℝ _ q311 q166 _ _ _
                               (@RankCircuits.Cash.Proof.ajs ℝ _ q166 _) (@RankCircuits.Cash.Proof.aj ℝ _ q311 _))
                             let q349 := RankCircuits.Cash.Proof.node q287 q311
                             have q350 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 675428062414520841723, 178569999999⟩ RankCircuits.Cash.Proof.eps) q349
                             have q351 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q287 q311) q350
                             have q352 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q248 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                             have q353 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q248) q166 q285 RankCircuits.Cash.Proof.z q166 q352 (@RankCircuits.Cash.Proof.azl ℝ q4 q166)
                             let q354 := RankCircuits.Cash.Proof.node q284 (RankCircuits.Cash.Proof.leaf ⟨97443671690985, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q355 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q353 (@RankCircuits.Cash.Proof.aj ℝ q4 q354 q166)
                             let q356 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 675428062414520841723, 178569999999⟩ RankCircuits.Cash.Proof.eps) q349
                             let q357 := RankCircuits.Cash.Proof.node q354 q166
                             have q358 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q351 q355 (@RankCircuits.Cash.Proof.aj ℝ q4 q356 q357)
                             have q359 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q308 q348 q358
                             have q360 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨675428062414520841723, 0, 178569999999⟩) (⟨0, 675428062414520841723, 178569999999⟩) rfl
                             have q361 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q146 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                             have q362 := @RankCircuits.Cash.Proof.left1 ℝ _ q195 q210 q311 RankCircuits.Cash.Proof.z q195 q310 (@RankCircuits.Cash.Proof.azr ℝ q4 q195)
                             have q363 := @RankCircuits.Cash.Proof.both ℝ _ q162 q215 q287 q311 RankCircuits.Cash.Proof.z q195 q195 q361 q362 (@RankCircuits.Cash.Proof.azl ℝ q4 q195)
                             have q364 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨675428062414520841723, 0, 178569999999⟩ RankCircuits.Cash.Proof.eps) q216 (RankCircuits.Cash.Proof.leaf
                               ⟨0, 675428062414520841723, 178569999999⟩ RankCircuits.Cash.Proof.eps) q349 RankCircuits.Cash.Proof.z q195 q195 q360 q363 (@RankCircuits.Cash.Proof.azl ℝ q4 q195)
                             have q365 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q200 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                             have q366 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨0, 97443671690985, 17856⟩) (⟨97443671690985, 0, 17856⟩) rfl
                             have q367 := @RankCircuits.Cash.Proof.both ℝ _ q211 (RankCircuits.Cash.Proof.leaf ⟨0, 97443671690985, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q284 (RankCircuits.Cash.Proof.leaf ⟨97443671690985, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                               (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q365 q366 q20
                             have q368 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q367 q314 q20
                             have q369 := @RankCircuits.Cash.Proof.both ℝ _ q240 q241 q356 q357 q195 RankCircuits.Cash.Proof.z q195 q364 q368 (@RankCircuits.Cash.Proof.azr ℝ q4 q195)
                             have q370 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q243 q359 q369
                             have q371 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q373 := fun (q1 : ¬2 * e.s ^ 4 ≤ 1) => have q35 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q34 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                               have q36 := (RankCircuits.Cash.L.negD _ _ 1 q23 (RankCircuits.Cash.L.packD _ _ q35) :); have q38 := (fun (q3 : RankCircuits.Cash.L.D q8 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q9 q10 q12
                               (@RankCircuits.Cash.Proof.azr ℝ q4 q8) _ 1 1 _ q16 (RankCircuits.Cash.L.packD _ _ q17) (RankCircuits.Cash.L.negD _ _ 2 q21 q36) q3 rfl :);
                               have q39 := (@RankCircuits.Cash.L.unpackD ℝ q4 q8 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q38) :);
                               have q372 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q39 q370 q371 :); (RankCircuits.Cash.Proof.hfalse q372 :)
                             exact Classical.byContradiction q373))
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := 1 - e.s ^ 4 - 1
     let q3 := |q2|
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q6 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
     have q7 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q6
     have q8 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 1 RankCircuits.Cash.Proof.eps))
     have q9 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 e.s) q7 q8
     have q10 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q9 (Env.Valid.s_pos v)
     have q11 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
     have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 1 1 q11) rfl
     have q13 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q10 q10 q12
     have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 2 2 q11) rfl
     have q15 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q13 q13 q14
     let q17 := |q2|
     have q18 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 e.s)
     have q19 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q12
     have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q19 q14
     let q21 := RankCircuits.Cash.Proof.pre e.s 4 RankCircuits.Cash.Proof.eps
     have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q23 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q21
     have q24 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q23
     have q25 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q20 q22) q24
     have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q27 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q26
     have q28 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q26 (@RankCircuits.Cash.Proof.azl ℝ q5 q23)
     have q29 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q25 q27 q28
     let q30 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
     have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q32 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q31
     let q33 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q30
     have q34 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q29 q32 (@RankCircuits.Cash.Proof.aj ℝ q5 q23 q33)
     have q36 := fun (q16 : q17 = q2) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q34 q16
     have q38 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q39 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21) q33
     have q40 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q29 q38) q32 q39
     have q42 := fun (q37 : q17 = -q2) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q40 q37
     have q43 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q5 q2)
     have q45 := @RankCircuits.Cash.Rules.div_rule ℝ q5 (2 * e.s ^ 4) 2
     have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q21) rfl
     have q47 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 2) q20 q46
     have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q11 rfl
     have q49 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 2) q48
     have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q21) rfl
     have q51 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q47 q49 q50
     have q52 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q45 q51) q22
     have q53 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q52 (@RankCircuits.Cash.Proof.ajs ℝ _ _ q23)
     have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q21) rfl
     have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q30) (@Eq.refl Bool true)
     let q60 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q21
     let q61 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q30
     have q62 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q58 q59 (@RankCircuits.Cash.Proof.aj ℝ q5 q60 q61)
     have q63 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl
     have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q30) rfl
     let q65 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q30
     have q66 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q58 q64 (@RankCircuits.Cash.Proof.aj ℝ q5 q60 q65)
     have q68 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q21 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
     have q69 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q30 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q70 := @RankCircuits.Cash.Proof.both ℝ _ q60 q61 q60 q65 q23 RankCircuits.Cash.Proof.z q23 q68 q69 (@RankCircuits.Cash.Proof.azr ℝ q5 q23)
     have q73 := fun (q1 : ¬q3 ≤ 2 * e.s ^ 4 / 2) => have q54 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q53 (@RankCircuits.Cash.Proof.negLE ℝ _ q3 _ q1) :); have q56 := (fun
       (q44 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21) q33)) => have q55 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q44 q54
       (@RankCircuits.Cash.Proof.both ℝ _ _ q33 q23 _ _ _ _ q22 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q30 _ _ rfl) q6) :); (RankCircuits.Cash.Proof.hfalse q55 :) :); have q57 := (Or.resolve_right (Or.imp q36 q42 (And.right
       (And.right q43))) q56 :); have q67 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q54 q63 q66 :); have q71 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _
       (RankCircuits.Cash.Proof.heqMul _ _ _ q57 q62) q67 q70 :); have q72 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q15 q71 q22 :); (RankCircuits.Cash.Proof.hfalse q72 :)
     exact Classical.byContradiction q73)
  have hp := hs.down.pow (e.d+6)
  rw [one_pow] at hp
  have h := hd.mul (hp.mul_right (mul_nonneg
    (Finset.prod_nonneg (s:=Finset.univ) (fun i _ => (ha.w_pos v i).le)) (pow_nonneg v.eps_pos.le 6)))
  rw [one_mul] at h
  exact (hw.trans h).widen (by (set_option backward.isDefEq.respectTransparency false in
                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                let q3 := Env.margin e + (e.s ^ 498 + Nat.cast (e.d + 6) * (2 * e.s ^ 4))
                                let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                have q5 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 124999⟩) rfl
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
                                have q15 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨198121, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                have q16 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q6 q7 q8 q9 q11 q13 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q14 q15) (@Eq.refl Bool true)
                                have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                  (⟨198121, 0, 0⟩) (⟨0, 198121, 0⟩) rfl
                                have q18 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                have q19 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q14 q17 q18
                                have q20 := RankCircuits.Cash.L.negD _ _ 1 q19 (RankCircuits.Cash.L.packD _ _ q16)
                                have q21 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 124999⟩) (⟨1, 0, 0⟩) q21 rfl
                                have q23 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 198121, 0⟩) (⟨1, 0, 124999⟩) (⟨0, 198121, 124999⟩) q23 rfl
                                have q25 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q22 q24 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                  (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                  (⟨0, 198121, 124999⟩) (⟨198121, 0, 124999⟩) rfl
                                have q28 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q26 q27 q18
                                have q29 := RankCircuits.Cash.L.negD _ _ _ q28 (RankCircuits.Cash.L.posScaleD _ _ _ 2 q5 q25 q20)
                                have q30 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨198121, 0, 124999⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q29
                                have q31 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                                have q32 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                  (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q33 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                                have q34 := RankCircuits.Cash.L.log2Upper _ _ q7 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q32 q33)
                                have q35 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q35 rfl
                                have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q23 rfl
                                have q38 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q36 q37 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                have q39 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q31 q38 (RankCircuits.Cash.L.packD _ _ q34)
                                have q40 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                                  (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q39
                                have q41 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨31841129379326158275500663, 0, 111606249999999999⟩) rfl
                                have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨31841129379326158275500663, 0, 111606249999999999⟩) (⟨31841129379326158275500663, 0, 111606249999999999⟩) q35 rfl
                                have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨31841129379326158275500663, 0, 111606249999999999⟩) (⟨0, 459370388262356777, 1116062499⟩) q23 rfl
                                have q44 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q42 q43 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                have q45 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q40 q41 q44
                                let q47 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast e.d) 1 RankCircuits.Cash.Proof.eps
                                let q48 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q47
                                let q49 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ RankCircuits.Cash.Proof.eps) q48
                                let q50 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q49) 1 RankCircuits.Cash.Proof.eps
                                let q51 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q50
                                let q52 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q48) 1 RankCircuits.Cash.Proof.eps
                                let q53 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q52
                                let q54 := RankCircuits.Cash.Proof.node q51 q53
                                have q55 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q49
                                have q56 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q48
                                have q57 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ RankCircuits.Cash.Proof.eps) q48
                                have q58 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨6, 0, 0⟩) rfl
                                have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) q35 rfl
                                have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q47) rfl
                                have q61 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q59 q60 q57
                                let q62 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ q47)
                                have q63 := RankCircuits.Cash.L.posScaleD _ _ _ _ q58 q61 (@RankCircuits.Cash.L.topD ℝ q4 q62)
                                have q65 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                have q66 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨8, 0, 0⟩) rfl
                                have q67 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨125, 0, 0⟩) rfl
                                have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨125, 0, 0⟩) (⟨1000, 0, 0⟩) q35 rfl
                                have q69 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl
                                have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q35 rfl
                                have q71 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                  (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q35 rfl
                                have q73 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                  (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q74 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q7 q7 q9 q9 q72 q73
                                have q75 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q74 q7 q69 q9 q70 q71
                                have q76 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                have q77 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q75 q65 q66 q67 q68 q76
                                have q78 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1000, 0⟩) (⟨1000, 0, 0⟩) rfl
                                have q79 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q78 (@RankCircuits.Cash.Proof.azl ℝ q4 q48)
                                have q80 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1000, 0, 0⟩) rfl
                                have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) q35 rfl
                                have q82 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl
                                have q83 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q80 q81 (RankCircuits.Cash.L.packD _ _ q82)
                                have q84 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999⟩) rfl
                                have q85 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast e.d)
                                have q86 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
                                have q87 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 1000) q86
                                have q88 := @RankCircuits.Cash.Proof.ajs ℝ q4 q48 (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps)
                                have q89 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q85 q87 q88
                                have q90 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q89 (And.left (Env.Valid.scales v))
                                have q91 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q92 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q78 q91 q18
                                have q93 := RankCircuits.Cash.L.negD _ _ 5 q92 (RankCircuits.Cash.L.packD _ _ q90)
                                have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) q35 rfl
                                have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q47) rfl
                                have q96 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q94 q95 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                have q97 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q84 q96 q93
                                have q98 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q99 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q47 (⟨0, 1, 999⟩) (⟨1, 0, 999⟩) rfl
                                have q100 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q98 q99 q18
                                have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) q35 rfl
                                have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q47) rfl
                                have q103 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps) q48
                                have q104 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q101 q102 q103
                                have q105 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q80 q104 (RankCircuits.Cash.L.negD _ _ _ q100 q97)
                                have q106 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                  (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                                have q107 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                  (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q108 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q109 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q107 q108 q18
                                have q110 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q109 q106 q18
                                let q111 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q53) (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                have q112 := RankCircuits.Cash.L.negD _ _ _ q110 (@RankCircuits.Cash.L.topD ℝ q4 q111)
                                have q113 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                  (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                have q114 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                  (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                let q115 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q52
                                have q116 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q114 (@RankCircuits.Cash.Proof.azl ℝ q4 q115)
                                have q117 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q116 q113 (@RankCircuits.Cash.Proof.azr ℝ q4 q115)
                                have q119 := fun (q64 : RankCircuits.Cash.L.D q48 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q56 q77 q79 q117 _ _ _ 7 q64 q83 q105 q112 (@Eq.refl Bool true)
                                have q120 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q58 q59 (RankCircuits.Cash.L.packD _ _ q82)
                                have q122 := fun (q46 : RankCircuits.Cash.L.D q54 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q55 q56 q57 (@RankCircuits.Cash.Proof.left1 ℝ _ q51 q53 _ _ q51
                                  (@RankCircuits.Cash.Proof.cLeaf ℝ _ q52 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q51)) _ _ _ _ q63 (RankCircuits.Cash.L.refute _ _ q119) q120 q46 rfl
                                have q123 := @RankCircuits.Cash.L.unpackD ℝ q4 q54 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q122)
                                have q124 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q45 q123 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q51 q53 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q51)
                                  (@RankCircuits.Cash.Proof.ajs ℝ _ _ q53) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                have q125 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 35713⟩) rfl
                                have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q12 rfl
                                have q127 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨35714, 0, 0⟩) (⟨1, 0, 0⟩) (⟨35714, 0, 0⟩) q127 rfl
                                have q129 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                  (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                                have q130 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨35714, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                have q131 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q129 q130
                                have q132 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q7 q65 q9 q67 q126 q128 q131 (@Eq.refl Bool true)
                                have q133 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨35714, 0, 0⟩) (⟨1, 0, 35713⟩) (⟨1, 0, 0⟩) q133 rfl
                                have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 35713⟩) (⟨0, 124388, 17856⟩) q23 rfl
                                have q136 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q134 q135 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                have q137 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q125 q136 (RankCircuits.Cash.L.packD _ _ q132)
                                have q138 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 124388, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q137
                                have q141 := fun (q139 : RankCircuits.Cash.L.D q111 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q56 q77 q79 q117 _ _ _ 2 (@RankCircuits.Cash.L.topD ℝ q4 q48) q83 q105
                                  (@RankCircuits.Cash.L.negD ℝ _ q111 _ 1 q110 q139) rfl
                                have q142 := RankCircuits.Cash.L.negD _ _ _ q110 (RankCircuits.Cash.L.refute _ _ q141)
                                let q143 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q115
                                have q144 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q143 (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.ge q142
                                let q146 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q50
                                let q147 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q146
                                let q148 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q147 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                have q149 := @RankCircuits.Cash.Proof.ajs ℝ q4 q48 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                have q150 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q151 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q150 (@RankCircuits.Cash.Proof.azl ℝ q4 q51)
                                have q152 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q153 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q98 q152 q18
                                have q154 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                have q155 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q153 q154
                                have q156 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                have q157 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q155 q156
                                have q158 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                have q159 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q158 (@RankCircuits.Cash.Proof.azl ℝ q4 q48)
                                have q160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) (⟨0, 36, 0⟩) q35 rfl
                                have q161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q47) rfl
                                have q162 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q160 q161 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                have q163 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 6, 0⟩) (⟨0, 6, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q47) rfl
                                have q164 := RankCircuits.Cash.Proof.preB (Nat.cast e.d) _ _ _ 1 1 q35
                                have q165 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q164 rfl
                                have q166 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q163 q165 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                have q167 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q47 (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                let q168 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast e.d) 2 RankCircuits.Cash.Proof.eps
                                let q169 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q168
                                have q170 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 36, 0⟩ RankCircuits.Cash.Proof.eps) q169
                                have q171 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 36, 0⟩ RankCircuits.Cash.Proof.eps) q169)
                                have q172 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q170 q167 q171
                                have q173 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q162 q166 q172
                                have q175 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                have q176 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q175 (@RankCircuits.Cash.Proof.azl ℝ q4 q48)
                                have q177 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) q35 rfl
                                have q178 := RankCircuits.Cash.L.negD _ _ 1 q98 (RankCircuits.Cash.L.packD _ _ q82)
                                have q179 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q58 q177 q178
                                have q181 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                  (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q182 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q108 q181 q18
                                have q183 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q26 q182 q18
                                have q184 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q53 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                  (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))))
                                have q185 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) q35 rfl
                                have q186 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q7 q6 q9 q8 q185 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                have q187 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                  (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q188 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q187 (@RankCircuits.Cash.Proof.left1 ℝ _ q115 _ _ _ q115 q32 (@RankCircuits.Cash.Proof.azr ℝ q4 q115)) (@RankCircuits.Cash.Proof.azl ℝ q4 q115)
                                have q190 := fun (q174 : RankCircuits.Cash.L.D q62 6) => have q180 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q58 q61 q174 :);
                                  (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q56 (RankCircuits.Cash.L.linkNeg _ _ _ q186 q175) q176 q188 _ _ _ 7 (RankCircuits.Cash.L.refute _ _ q119) q179 q180
                                     (RankCircuits.Cash.L.negD _ _ _ q183 q184) (@Eq.refl Bool true) :)
                                have q191 := RankCircuits.Cash.L.posScaleD _ _ _ _ q58 q61 (RankCircuits.Cash.L.refute _ _ q190)
                                have q192 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                have q193 := RankCircuits.Cash.L.posScaleD _ _ _ _ q58 q59 q192
                                let q195 := RankCircuits.Cash.Proof.node q147 q115
                                let q196 := RankCircuits.Cash.Proof.pre e.s 498 RankCircuits.Cash.Proof.eps
                                let q197 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q196
                                have q198 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q197
                                have q199 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨12, 0, 0⟩) (⟨12, 0, 0⟩) (⟨144, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 4 4 q35) rfl
                                have q200 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨12, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 12, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 4 498 q35) rfl
                                have q201 := RankCircuits.Cash.Proof.preB e.s _ _ _ 4 4 (@RankCircuits.Cash.Proof.epsL ℝ q4 q47)
                                have q202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨12, 0, 0⟩) (⟨2, 0, 0⟩) (⟨24, 0, 0⟩) q201 rfl
                                let q203 := RankCircuits.Cash.Proof.pre e.s 8 q47
                                let q204 := RankCircuits.Cash.Proof.leaf ⟨24, 0, 0⟩ q203
                                let q205 := RankCircuits.Cash.Proof.pre e.s 502 RankCircuits.Cash.Proof.eps
                                have q206 := @RankCircuits.Cash.Proof.ajs ℝ q4 q204 (RankCircuits.Cash.Proof.leaf ⟨0, 12, 0⟩ q205)
                                have q207 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q202 q200 q206
                                let q208 := RankCircuits.Cash.Proof.leaf ⟨144, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 8 RankCircuits.Cash.Proof.eps)
                                have q209 := @RankCircuits.Cash.Proof.aj ℝ q4 q208 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 12, 0⟩ q205) q204)
                                have q210 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q199 q207 q209
                                have q211 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 4 4 q164) rfl
                                have q212 := RankCircuits.Cash.Proof.preB e.s _ _ _ 4 498 (@RankCircuits.Cash.Proof.epsR ℝ q4 q47)
                                have q213 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q212 rfl
                                let q214 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 8 q168)
                                let q215 := RankCircuits.Cash.Proof.pre e.s 502 q47
                                have q216 := @RankCircuits.Cash.Proof.ajs ℝ q4 q214 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q215)
                                have q217 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q211 q213 q216
                                have q218 := RankCircuits.Cash.Proof.preB e.s _ _ _ 498 498 q35
                                have q219 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q218 rfl
                                have q220 := RankCircuits.Cash.Proof.preB e.s _ _ _ 498 4 (@RankCircuits.Cash.Proof.epsL ℝ q4 q47)
                                have q221 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q220 rfl
                                let q222 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q215
                                let q223 := RankCircuits.Cash.Proof.pre e.s 996 RankCircuits.Cash.Proof.eps
                                let q224 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q223
                                have q225 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q221 q219 (@RankCircuits.Cash.Proof.aj ℝ q4 q222 q224)
                                have q226 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q215 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                let q227 := RankCircuits.Cash.Proof.node q214 q224
                                have q228 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q226 (@RankCircuits.Cash.Proof.aj ℝ q4 q214 q224) (@RankCircuits.Cash.Proof.azl ℝ q4 q227)
                                have q229 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q217 q225 q228
                                have q230 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (⟨12, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 498 4 q35) rfl
                                let q231 := RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ q205
                                have q232 := RankCircuits.Cash.Proof.preB e.s _ _ _ 4 4 (@RankCircuits.Cash.Proof.epsR ℝ q4 q47)
                                have q233 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨12, 0, 0⟩) (⟨24, 0, 0⟩) q232 rfl
                                have q234 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q233 q230 (@RankCircuits.Cash.Proof.ajs ℝ q4 q204 q231)
                                have q235 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.node q231 q204) q227
                                have q236 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q234 q229 q235
                                have q237 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q205 (⟨0, 12, 0⟩) (⟨12, 0, 0⟩) rfl
                                have q238 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q203 (⟨24, 0, 0⟩) (⟨24, 0, 0⟩) (⟨48, 0, 0⟩) rfl
                                let q239 := RankCircuits.Cash.Proof.leaf ⟨48, 0, 0⟩ q203
                                have q240 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q237 q238 (@RankCircuits.Cash.Proof.azl ℝ q4 q239)
                                have q241 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q208 q227) q239
                                have q242 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q208 q227) q240 q241
                                have q243 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q210 q236 q242
                                have q244 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨12, 0, 0⟩) rfl
                                let q245 := RankCircuits.Cash.Proof.pre e.s 4 RankCircuits.Cash.Proof.eps
                                have q246 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (⟨12, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q245) rfl
                                have q247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 11⟩) (⟨12, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q196) rfl
                                let q248 := RankCircuits.Cash.Proof.pre e.s 4 q47
                                have q249 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨12, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q248) (@Eq.refl Bool true)
                                let q250 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q248
                                have q251 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q249 q247 (@RankCircuits.Cash.Proof.aj ℝ q4 q250 q197)
                                let q252 := RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ q245
                                let q253 := RankCircuits.Cash.Proof.node q250 q197
                                have q254 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q246 q251 (@RankCircuits.Cash.Proof.aj ℝ q4 q252 q253)
                                let q256 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q245
                                let q257 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ q248
                                let q258 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 11⟩ q196
                                let q259 := RankCircuits.Cash.Proof.node q257 q258
                                let q261 := RankCircuits.Cash.Proof.node q256 q257
                                have q263 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 2 2 q35) rfl
                                let q265 := RankCircuits.Cash.Proof.pre e.s 2 RankCircuits.Cash.Proof.eps
                                let q266 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q265
                                have q267 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 1 1 q35) rfl
                                have q268 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q18
                                let q269 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 1 RankCircuits.Cash.Proof.eps)
                                have q270 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 e.s) q268 (@RankCircuits.Cash.Proof.azr ℝ q4 q269)
                                have q271 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q270 (And.left (And.right (Env.Valid.scales v)))
                                have q273 := fun (q264 : RankCircuits.Cash.L.D q266 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q267 1 1 _ (RankCircuits.Cash.L.packD _ _ q271) (RankCircuits.Cash.L.packD _ _ q271) q264 rfl
                                have q275 := fun (q262 : RankCircuits.Cash.L.D q256 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q263 _ _ _ (RankCircuits.Cash.L.refute _ _ q273) (RankCircuits.Cash.L.refute _ _ q273) q262 rfl
                                have q276 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q245) rfl
                                have q277 := RankCircuits.Cash.Proof.preR e.s _ _ _ 4 (@RankCircuits.Cash.Proof.epsR ℝ q4 q47)
                                have q278 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨1, 0, 0⟩) (⟨1, 0, 5⟩) q277 rfl
                                have q279 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ q47) q256 q256 q257 q261 q276 q278
                                  (@RankCircuits.Cash.Proof.aj ℝ q4 q256 q257)
                                have q281 := fun (q260 : RankCircuits.Cash.L.D q261 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q279 _ _ _ (RankCircuits.Cash.L.refute _ _ q190) (RankCircuits.Cash.L.refute _ _ q275) q260
                                  (@Eq.refl Bool true)
                                have q282 := RankCircuits.Cash.L.posScaleD _ _ _ _ q244 (@RankCircuits.Cash.Proof.mulL ℝ _ q256 q257 _ q252 q250 _ q246 q249 (@RankCircuits.Cash.Proof.aj ℝ _ q252 q250)) (RankCircuits.Cash.L.refute _ _ q281)
                                have q283 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q196 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q285 := RankCircuits.Cash.Proof.preB e.s _ _ _ 249 249 q35
                                have q286 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q285 rfl
                                let q288 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 249 RankCircuits.Cash.Proof.eps)
                                have q289 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 248 1 q35) rfl
                                let q291 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 248 RankCircuits.Cash.Proof.eps)
                                have q292 := RankCircuits.Cash.Proof.preB e.s _ _ _ 124 124 q35
                                have q293 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q292 rfl
                                let q295 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 124 RankCircuits.Cash.Proof.eps)
                                have q296 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 62 62 q35) rfl
                                let q298 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 62 RankCircuits.Cash.Proof.eps)
                                have q299 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 31 31 q35) rfl
                                let q301 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 31 RankCircuits.Cash.Proof.eps)
                                have q302 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 30 1 q35) rfl
                                let q304 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 30 RankCircuits.Cash.Proof.eps)
                                have q305 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 15 15 q35) rfl
                                let q307 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 15 RankCircuits.Cash.Proof.eps)
                                have q308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 14 1 q35) rfl
                                let q310 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 14 RankCircuits.Cash.Proof.eps)
                                have q311 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 7 7 q35) rfl
                                let q313 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 7 RankCircuits.Cash.Proof.eps)
                                have q314 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 6 1 q35) rfl
                                let q316 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 6 RankCircuits.Cash.Proof.eps)
                                have q317 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 3 3 q35) rfl
                                let q319 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 3 RankCircuits.Cash.Proof.eps)
                                have q320 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 2 1 q35) rfl
                                have q322 := fun (q318 : RankCircuits.Cash.L.D q319 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q320 _ 1 _ (RankCircuits.Cash.L.refute _ _ q273) (RankCircuits.Cash.L.packD _ _ q271) q318 rfl
                                have q324 := fun (q315 : RankCircuits.Cash.L.D q316 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q317 _ _ _ (RankCircuits.Cash.L.refute _ _ q322) (RankCircuits.Cash.L.refute _ _ q322) q315 rfl
                                have q326 := fun (q312 : RankCircuits.Cash.L.D q313 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q314 _ 1 _ (RankCircuits.Cash.L.refute _ _ q324) (RankCircuits.Cash.L.packD _ _ q271) q312 rfl
                                have q328 := fun (q309 : RankCircuits.Cash.L.D q310 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q311 _ _ _ (RankCircuits.Cash.L.refute _ _ q326) (RankCircuits.Cash.L.refute _ _ q326) q309 rfl
                                have q330 := fun (q306 : RankCircuits.Cash.L.D q307 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q308 _ 1 _ (RankCircuits.Cash.L.refute _ _ q328) (RankCircuits.Cash.L.packD _ _ q271) q306 rfl
                                have q332 := fun (q303 : RankCircuits.Cash.L.D q304 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q305 _ _ _ (RankCircuits.Cash.L.refute _ _ q330) (RankCircuits.Cash.L.refute _ _ q330) q303 rfl
                                have q334 := fun (q300 : RankCircuits.Cash.L.D q301 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q302 _ 1 _ (RankCircuits.Cash.L.refute _ _ q332) (RankCircuits.Cash.L.packD _ _ q271) q300 rfl
                                have q336 := fun (q297 : RankCircuits.Cash.L.D q298 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q299 _ _ _ (RankCircuits.Cash.L.refute _ _ q334) (RankCircuits.Cash.L.refute _ _ q334) q297 rfl
                                have q338 := fun (q294 : RankCircuits.Cash.L.D q295 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q296 _ _ _ (RankCircuits.Cash.L.refute _ _ q336) (RankCircuits.Cash.L.refute _ _ q336) q294 rfl
                                have q340 := fun (q290 : RankCircuits.Cash.L.D q291 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q293 _ _ _ (RankCircuits.Cash.L.refute _ _ q338) (RankCircuits.Cash.L.refute _ _ q338) q290 rfl
                                have q342 := fun (q287 : RankCircuits.Cash.L.D q288 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q289 _ 1 _ (RankCircuits.Cash.L.refute _ _ q340) (RankCircuits.Cash.L.packD _ _ q271) q287 rfl
                                have q344 := fun (q284 : RankCircuits.Cash.L.D q197 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q286 _ _ _ (RankCircuits.Cash.L.refute _ _ q342) (RankCircuits.Cash.L.refute _ _ q342) q284 rfl
                                have q345 := RankCircuits.Cash.L.negD _ _ _ q283 (RankCircuits.Cash.L.refute _ _ q344)
                                let q346 := RankCircuits.Cash.Proof.node q252 q250
                                have q347 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q346
                                have q348 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q283 (@RankCircuits.Cash.Proof.azr ℝ q4 q250)
                                have q349 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q348 (@RankCircuits.Cash.Proof.aj ℝ q4 q252 q250)
                                let q350 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q197) 1 RankCircuits.Cash.Proof.eps
                                have q351 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q350 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                let q352 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q346) 1 RankCircuits.Cash.Proof.eps
                                let q353 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q352
                                have q354 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q351 (@RankCircuits.Cash.Proof.azl ℝ q4 q353)
                                have q356 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q350 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q357 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q352 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                let q358 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q350
                                let q359 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q352
                                let q360 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q350
                                have q361 := @RankCircuits.Cash.Proof.both ℝ _ q358 q359 q360 q353 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q356 q357 q18
                                have q362 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.node q358 q359)
                                have q364 := fun (q255 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q256 q259) 6) => have q355 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q244 q254 q255 :);
                                  (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q347 (RankCircuits.Cash.L.linkNeg _ _ _ q198 q283) q349 q354 _ 2 _ 7 q282 q345 q355 (RankCircuits.Cash.L.negD _ _ _ q361 q362) (@Eq.refl Bool true) :)
                                have q365 := RankCircuits.Cash.L.posScaleD _ _ _ _ q244 q254 (RankCircuits.Cash.L.refute _ _ q364)
                                have q366 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q246 q249 (@RankCircuits.Cash.Proof.aj ℝ q4 q252 q250)
                                have q367 := RankCircuits.Cash.L.posScaleD _ _ _ _ q244 q366 (@RankCircuits.Cash.L.topD ℝ q4 q261)
                                let q369 := RankCircuits.Cash.Proof.pre e.s 100 RankCircuits.Cash.Proof.eps
                                let q370 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q369
                                let q371 := RankCircuits.Cash.Proof.node q252 q370
                                let q372 := RankCircuits.Cash.Proof.node q371 q253
                                let q373 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q372) 1 RankCircuits.Cash.Proof.eps
                                let q374 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q373
                                let q375 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q266) 1 RankCircuits.Cash.Proof.eps
                                let q376 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q375
                                let q377 := RankCircuits.Cash.Proof.node q374 q376
                                have q378 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q372
                                have q379 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q266
                                have q380 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q265 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q381 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q380 (@RankCircuits.Cash.Proof.azl ℝ q4 q197)
                                have q382 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q381 (@RankCircuits.Cash.Proof.aj ℝ q4 q250 q197)
                                have q383 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q382 (@RankCircuits.Cash.Proof.aj ℝ q4 q371 q253)
                                have q384 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 11⟩) (⟨12, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q369) rfl
                                have q385 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q246 q384 (@RankCircuits.Cash.Proof.aj ℝ q4 q252 q370)
                                let q386 := RankCircuits.Cash.Proof.node q256 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 11⟩ q369)
                                have q387 := @RankCircuits.Cash.Proof.mulL ℝ _ q386 q259 (RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ RankCircuits.Cash.Proof.eps) q371 q253 q372 q385 q251 (@RankCircuits.Cash.Proof.aj ℝ q4 q371 q253)
                                have q388 := RankCircuits.Cash.L.posScaleD _ _ _ _ q244 q387 (@RankCircuits.Cash.L.topD ℝ _ _)
                                have q389 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 11⟩) (⟨12, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q265) rfl
                                have q390 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q265) q197
                                have q391 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q389 q247 q390
                                have q392 := @RankCircuits.Cash.Proof.aj ℝ q4 q250 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q265) q197)
                                have q393 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q249 q391 q392
                                have q394 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q385 q393 (@RankCircuits.Cash.Proof.aj ℝ _ q371 _)
                                have q395 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 11⟩) rfl
                                have q396 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨12, 0, 0⟩) (⟨1, 0, 11⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q245) rfl
                                have q397 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 11⟩) (⟨1, 0, 11⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q369) rfl
                                have q398 := @RankCircuits.Cash.Proof.aj ℝ q4 q256 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 11⟩ q369)
                                have q399 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q396 q397 q398
                                have q400 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 11⟩) (⟨1, 0, 5⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q248) rfl
                                have q401 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 11⟩) (⟨0, 1, 11⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q265) rfl
                                have q402 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 11⟩) (⟨1, 0, 11⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q196) rfl
                                have q403 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 11⟩ q265) q258
                                have q404 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q401 q402 q403
                                let q405 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 11⟩ q265) q258
                                have q406 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q400 q404 (@RankCircuits.Cash.Proof.aj ℝ q4 q257 q405)
                                have q407 := @RankCircuits.Cash.Proof.aj ℝ q4 q386 (RankCircuits.Cash.Proof.node q257 q405)
                                have q408 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q399 q406 q407
                                have q409 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 e.s)
                                have q410 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q409 q267
                                have q411 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q410 (@RankCircuits.Cash.Proof.normAtom ℝ q4 e.s) q320
                                have q412 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q411 q317
                                have q413 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 6 6 q35) rfl
                                have q414 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q412 q413
                                have q415 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 12 12 q35) rfl
                                have q416 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q414 q415
                                have q417 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 24 1 q35) rfl
                                have q418 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q416 (@RankCircuits.Cash.Proof.normAtom ℝ q4 e.s) q417
                                have q419 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 25 25 q35) rfl
                                have q420 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q418 q419
                                have q421 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 50 50 q35) rfl
                                have q422 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q420 q421
                                have q423 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q412 (@RankCircuits.Cash.Proof.normAtom ℝ q4 e.s) q314
                                have q424 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q423 q311
                                have q425 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q424 (@RankCircuits.Cash.Proof.normAtom ℝ q4 e.s) q308
                                have q426 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q425 q305
                                have q427 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q426 (@RankCircuits.Cash.Proof.normAtom ℝ q4 e.s) q302
                                have q428 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q427 q299
                                have q429 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q428 q296
                                have q430 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q429 q293
                                have q431 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q430 (@RankCircuits.Cash.Proof.normAtom ℝ q4 e.s) q289
                                have q432 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q431 q286
                                have q433 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q85 (@RankCircuits.Cash.Proof.normNat ℝ q4 6) q149
                                have q434 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ q4 e.d 6) q433
                                have q435 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q410 q263
                                have q436 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q245) rfl
                                have q437 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 2) q435 q436
                                have q438 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨2, 0, 0⟩) (⟨12, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q245) rfl
                                have q439 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q277 rfl
                                let q440 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q245
                                have q441 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ RankCircuits.Cash.Proof.eps) q48 q440 q252 q250 q346 q438 q439 (@RankCircuits.Cash.Proof.aj ℝ q4 q252 q250)
                                have q442 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q434 q437 q441
                                have q443 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q432 q442 (@RankCircuits.Cash.Proof.right1 ℝ _ q252 q250 q197 q253 _ (@RankCircuits.Cash.Proof.ajs ℝ _ q197 q250)
                                  (@RankCircuits.Cash.Proof.aj ℝ q4 q252 q253))
                                have q444 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q370 q252) (@RankCircuits.Cash.Proof.aj ℝ q4 q371 q253)
                                have q445 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q422 q443 q444
                                have q446 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q265 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q447 := RankCircuits.Cash.Proof.normSub q3 _ _ _ _ q445 (RankCircuits.Cash.Proof.normNeg _ _ _ q410 q446) (@RankCircuits.Cash.Proof.left1 ℝ _ q371 q253 _ _ _
                                  (@RankCircuits.Cash.Proof.left1 ℝ _ q250 q197 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q197 _) q392) (@RankCircuits.Cash.Proof.aj ℝ _ q371 _))
                                let q455 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q373
                                let q456 := RankCircuits.Cash.Proof.node q252 q253
                                let q457 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q456) 1 RankCircuits.Cash.Proof.eps
                                let q458 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q457
                                let q459 := RankCircuits.Cash.Proof.node q455 q458
                                let q460 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q459
                                have q461 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q252 q370) (@RankCircuits.Cash.Proof.aj ℝ q4 q371 q253)
                                have q462 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q456
                                have q463 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q370
                                have q464 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q374 (RankCircuits.Cash.Proof.leaf
                                  ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q374 q150 (@RankCircuits.Cash.Proof.azl ℝ q4 q374)
                                have q465 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q373 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q466 := @RankCircuits.Cash.Proof.left0 ℝ _ q455 q458 q374 RankCircuits.Cash.Proof.z q458 q465 (@RankCircuits.Cash.Proof.azl ℝ q4 q458)
                                have q467 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q459 (RankCircuits.Cash.Proof.leaf
                                  ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q374 RankCircuits.Cash.Proof.z q458 q458 q98 q466 (@RankCircuits.Cash.Proof.azl ℝ q4 q458)
                                have q468 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨12, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 12, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 4 100 q35) rfl
                                have q469 := @RankCircuits.Cash.Proof.ajs ℝ q4 q208 (RankCircuits.Cash.Proof.leaf ⟨0, 12, 0⟩ (RankCircuits.Cash.Proof.pre e.s 104 RankCircuits.Cash.Proof.eps))
                                have q470 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q199 q468 q469
                                have q471 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (⟨12, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 100 4 q35) rfl
                                have q472 := RankCircuits.Cash.Proof.preB e.s _ _ _ 100 100 q35
                                have q473 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q472 rfl
                                let q474 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre e.s 200 RankCircuits.Cash.Proof.eps)
                                have q475 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 104 RankCircuits.Cash.Proof.eps)) q474
                                have q476 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q471 q473 q475
                                have q477 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre e.s 104 RankCircuits.Cash.Proof.eps) (⟨0, 12, 0⟩) (⟨12, 0, 0⟩) rfl
                                have q478 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q477 (@RankCircuits.Cash.Proof.aj ℝ q4 q208 q474) (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                have q479 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q470 q476 q478
                                have q480 := RankCircuits.Cash.Proof.preB e.s _ _ _ 100 4 (@RankCircuits.Cash.Proof.epsL ℝ q4 q47)
                                have q481 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q480 rfl
                                let q482 := RankCircuits.Cash.Proof.pre e.s 104 q47
                                let q483 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q482
                                have q484 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q202 q481 (@RankCircuits.Cash.Proof.ajs ℝ q4 q204 q483)
                                have q485 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨12, 0, 0⟩) (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 4 498 q35) rfl
                                have q486 := RankCircuits.Cash.Proof.preB e.s _ _ _ 100 498 q35
                                have q487 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q486 rfl
                                let q488 := RankCircuits.Cash.Proof.pre e.s 598 RankCircuits.Cash.Proof.eps
                                have q489 := @RankCircuits.Cash.Proof.ajs ℝ q4 q231 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q488)
                                have q490 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q485 q487 q489
                                let q491 := RankCircuits.Cash.Proof.node q483 q204
                                let q492 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q488) q231
                                have q493 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q484 q490 (@RankCircuits.Cash.Proof.ajs ℝ q4 q491 q492)
                                have q494 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q479 q493 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                have q495 := RankCircuits.Cash.Proof.preB e.s _ _ _ 4 100 (@RankCircuits.Cash.Proof.epsR ℝ q4 q47)
                                have q496 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q495 rfl
                                let q497 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q482
                                have q498 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q233 q496 (@RankCircuits.Cash.Proof.ajs ℝ q4 q204 q497)
                                have q499 := RankCircuits.Cash.Proof.preB e.s _ _ _ 498 100 q35
                                have q500 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q499 rfl
                                have q501 := @RankCircuits.Cash.Proof.ajs ℝ q4 q231 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q488)
                                have q502 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q230 q500 q501
                                let q503 := RankCircuits.Cash.Proof.node q497 q204
                                let q504 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q488) q231
                                have q505 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q498 q502 (@RankCircuits.Cash.Proof.ajs ℝ q4 q503 q504)
                                have q506 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q212 rfl
                                have q507 := @RankCircuits.Cash.Proof.mulR ℝ _ q250 q197 q250 q214 q222 (RankCircuits.Cash.Proof.node q222 q214) q211 q506 (@RankCircuits.Cash.Proof.ajs ℝ q4 q214 q222)
                                have q508 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q218 rfl
                                let q509 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q223
                                have q510 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q221 q508 (@RankCircuits.Cash.Proof.aj ℝ q4 q222 q509)
                                have q511 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q215 (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                let q512 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q215
                                let q513 := RankCircuits.Cash.Proof.node q214 q509
                                have q514 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q511 (@RankCircuits.Cash.Proof.aj ℝ q4 q214 q509) (@RankCircuits.Cash.Proof.aj ℝ q4 q512 q513)
                                have q515 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q507 q510 q514
                                have q516 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.node q504 q503) (RankCircuits.Cash.Proof.node q512 q513)
                                have q517 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q505 q515 q516
                                let q518 := RankCircuits.Cash.Proof.node q208 q474
                                let q519 := RankCircuits.Cash.Proof.node q512 q518
                                have q520 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q518 q512) (@RankCircuits.Cash.Proof.aj ℝ q4 q519 q513)
                                have q521 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q488 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q522 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q205 (⟨12, 0, 0⟩) (⟨12, 0, 0⟩) (⟨24, 0, 0⟩) rfl
                                let q523 := RankCircuits.Cash.Proof.leaf ⟨24, 0, 0⟩ q205
                                have q524 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q521 q522 (@RankCircuits.Cash.Proof.azl ℝ q4 q523)
                                have q525 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q482 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                have q526 := @RankCircuits.Cash.Proof.both ℝ _ q483 q204 q497 q204 RankCircuits.Cash.Proof.z q239 q239 q525 q238 (@RankCircuits.Cash.Proof.azl ℝ q4 q239)
                                let q527 := RankCircuits.Cash.Proof.node q523 q239
                                have q528 := @RankCircuits.Cash.Proof.both ℝ _ q492 q491 q504 q503 q523 q239 q527 q524 q526 (@RankCircuits.Cash.Proof.aj ℝ q4 q523 q239)
                                have q529 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q519 q513) q527
                                have q530 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q520 q528 q529
                                have q531 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q494 q517 q530
                                have q536 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q319
                                have q537 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q316
                                let q538 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q319) 1 RankCircuits.Cash.Proof.eps
                                have q539 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q538 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q540 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q538 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                let q541 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q316) 1 RankCircuits.Cash.Proof.eps
                                let q542 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q541
                                have q543 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q540 (@RankCircuits.Cash.Proof.azr ℝ q4 q542)
                                have q544 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q536 q537 q317 q539 q543
                                have q545 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q544)
                                have q546 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q541) (@Eq.refl Bool true)
                                have q547 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 16, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q538) (@Eq.refl Bool true)
                                let q548 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q541
                                let q549 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q538
                                have q550 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q546 q547 (@RankCircuits.Cash.Proof.aj ℝ q4 q548 q549)
                                have q552 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 50 RankCircuits.Cash.Proof.eps))
                                let q553 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 50 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
                                have q554 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q553 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q555 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q553 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                let q556 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q370) 1 RankCircuits.Cash.Proof.eps
                                let q557 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q556
                                have q558 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q555 (@RankCircuits.Cash.Proof.azr ℝ q4 q557)
                                have q559 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q552 q463 q421 q554 q558
                                have q560 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q559)
                                have q561 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q556) (@Eq.refl Bool true)
                                have q562 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q553) (@Eq.refl Bool true)
                                let q563 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q556
                                let q564 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q553
                                have q565 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q561 q562 (@RankCircuits.Cash.Proof.aj ℝ q4 q563 q564)
                                have q567 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2990322591871514902273, 0, 31887499999⟩) rfl
                                have q568 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2990322591871514902273, 0, 31887499999⟩) (⟨2990322591871514902273, 0, 31887499999⟩) q35 rfl
                                have q569 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨2990322591871514902273, 0, 31887499999⟩) (⟨0, 345129881215736, 2550⟩) q23 rfl
                                have q570 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q568 q569 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                have q571 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q40 q567 q570
                                let q572 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q374 q548) q563
                                have q573 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨2990322591871514902273, 0, 31887499999⟩ RankCircuits.Cash.Proof.eps) q572
                                let q574 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2990322591871514902273, 0, 31887499999⟩ RankCircuits.Cash.Proof.eps) q572
                                let q575 := RankCircuits.Cash.Proof.node q564 q549
                                have q576 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q573 (@RankCircuits.Cash.Proof.aj ℝ q4 q574 q575)
                                have q577 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 345129881215736, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q376
                                have q578 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q574 q575) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 345129881215736, 2550⟩ (RankCircuits.Cash.Proof.pre
                                  (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q376)
                                have q579 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q576 q577 q578
                                have q581 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl
                                let q582 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 12 RankCircuits.Cash.Proof.eps)
                                have q583 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q582
                                have q584 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q541 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q585 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q541 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                let q586 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q582) 1 RankCircuits.Cash.Proof.eps
                                let q587 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q586
                                have q588 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q585 (@RankCircuits.Cash.Proof.azl ℝ q4 q587)
                                have q589 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q537 q583 q413 q584 q588
                                have q590 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q586 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q591 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q585 q590 q18
                                have q592 := RankCircuits.Cash.L.negD _ _ 4 q591 (RankCircuits.Cash.L.packD _ _ q589)
                                have q593 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q541) rfl
                                have q594 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q586) rfl
                                let q595 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q586
                                have q596 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q593 q594 (@RankCircuits.Cash.Proof.aj ℝ q4 q542 q595)
                                have q597 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q581 q596 q592
                                have q598 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q542 q595) RankCircuits.Cash.Proof.Kind.eq q597
                                have q599 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q541) rfl
                                have q600 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨16, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q586) rfl
                                let q601 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q541
                                let q602 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q586
                                have q603 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q599 q600 (@RankCircuits.Cash.Proof.aj ℝ q4 q601 q602)
                                let q604 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 25 RankCircuits.Cash.Proof.eps)
                                have q605 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q604
                                let q606 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q604) 1 RankCircuits.Cash.Proof.eps
                                have q607 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q606 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q608 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q606 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q609 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q553)
                                have q610 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q608 q609
                                have q611 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q605 q552 q419 q607 q610
                                have q612 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q611)
                                have q613 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q553) rfl
                                have q614 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q606) (@Eq.refl Bool true)
                                let q615 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q553
                                let q616 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q606
                                have q617 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q613 q614 (@RankCircuits.Cash.Proof.aj ℝ q4 q615 q616)
                                let q619 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q269) 1 RankCircuits.Cash.Proof.eps
                                let q620 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q619
                                let q621 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q538) q620) q376
                                have q622 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q269
                                have q623 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q379 q622 q536 q320 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.both ℝ _ _ q376 _ _ _ _ _
                                  (@RankCircuits.Cash.Proof.left1 ℝ _ _ q620 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q619 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q375 _ _
                                  (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
                                have q624 := @RankCircuits.Cash.L.weaken ℝ _ q319 1 3 rfl (RankCircuits.Cash.L.refute _ _ q322)
                                have q626 := fun (q618 : RankCircuits.Cash.L.D q621 3) => RankCircuits.Cash.L.orClash _ _ _ _ q623 q624 q618
                                have q627 := @RankCircuits.Cash.L.unpackD ℝ q4 q621 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q626)
                                have q628 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q375) rfl
                                have q629 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q538) rfl
                                have q630 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q619) rfl
                                let q631 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q538
                                let q632 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q619
                                have q633 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q629 q630 (@RankCircuits.Cash.Proof.aj ℝ q4 q631 q632)
                                let q634 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q375
                                have q635 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q631 q632) q634
                                have q636 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q633 q628 q635
                                have q637 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q612 q617) (RankCircuits.Cash.Proof.heqMul _ _ _ q627 q636) (@RankCircuits.Cash.Proof.both ℝ _ q615 q616 _ q634 _ _ _
                                  (@RankCircuits.Cash.Proof.right0 ℝ _ q631 q632 q615 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q615 q631) (@RankCircuits.Cash.Proof.aj ℝ _ _ q632)) (@RankCircuits.Cash.Proof.aj ℝ _ q616 q634)
                                  (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                have q638 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q619 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q639 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q619 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                let q640 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q375
                                have q641 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q639 (@RankCircuits.Cash.Proof.azl ℝ q4 q640)
                                have q642 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q622 q379 q267 q638 q641
                                have q643 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q375 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q644 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q639 q643 q18
                                have q645 := RankCircuits.Cash.L.negD _ _ 4 q644 (RankCircuits.Cash.L.packD _ _ q642)
                                have q646 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q619) rfl
                                have q647 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q375) rfl
                                have q648 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q646 q647 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                have q649 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q581 q648 q645
                                let q650 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q619
                                have q651 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q650 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q375)) RankCircuits.Cash.Proof.Kind.eq q649
                                have q652 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨62, 0, 0⟩) (⟨62, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q619) rfl
                                have q653 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨62, 0, 0⟩) (⟨0, 31, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q375) rfl
                                have q654 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q652 q653 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                have q655 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q619 (⟨32, 0, 0⟩) (⟨62, 0, 0⟩) (⟨94, 0, 0⟩) rfl
                                let q656 := RankCircuits.Cash.Proof.node q615 q631
                                let q657 := RankCircuits.Cash.Proof.leaf ⟨94, 0, 0⟩ q619
                                have q658 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q655 (@RankCircuits.Cash.Proof.aj ℝ q4 q656 q657)
                                have q659 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q375 (⟨32, 0, 0⟩) (⟨0, 31, 0⟩) (⟨1, 0, 0⟩) rfl
                                let q660 := RankCircuits.Cash.Proof.node q616 q640
                                have q661 := @RankCircuits.Cash.Proof.left1 ℝ _ q616 q634 (RankCircuits.Cash.Proof.leaf ⟨0, 31, 0⟩ q375) q640 q660 q659 (@RankCircuits.Cash.Proof.aj ℝ q4 q616 q640)
                                let q662 := RankCircuits.Cash.Proof.node q656 q657
                                have q663 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q658 q661 (@RankCircuits.Cash.Proof.aj ℝ q4 q662 q660)
                                have q664 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q637 (RankCircuits.Cash.Proof.heqMul _ _ _ q651 q654) q663
                                have q665 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q598 q603) q664 (@RankCircuits.Cash.Proof.right0 ℝ _ q662 q660 _ _ _
                                  (@RankCircuits.Cash.Proof.left1 ℝ _ q601 q602 q662 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q602 q662) (@RankCircuits.Cash.Proof.aj ℝ _ q601 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q660))
                                have q666 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q541 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                                have q667 := @RankCircuits.Cash.Proof.left1 ℝ _ q374 q548 q601 RankCircuits.Cash.Proof.z q374 q666 (@RankCircuits.Cash.Proof.azr ℝ q4 q374)
                                let q668 := RankCircuits.Cash.Proof.node q374 q563
                                have q669 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.node q374 q548) q563 q601 q374 q668 q667 (@RankCircuits.Cash.Proof.aj ℝ q4 q374 q563)
                                have q670 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨2990322591871514902273, 0, 31887499999⟩ RankCircuits.Cash.Proof.eps) q668
                                have q671 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q669 q670
                                have q672 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q553 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                have q673 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q538 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                have q674 := @RankCircuits.Cash.Proof.both ℝ _ q564 q549 q615 q631 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q672 q673 q18
                                have q675 := @RankCircuits.Cash.Proof.right0 ℝ _ q656 q657 q575 RankCircuits.Cash.Proof.z q657 q674 (@RankCircuits.Cash.Proof.azl ℝ q4 q657)
                                let q676 := RankCircuits.Cash.Proof.node q602 q657
                                have q677 := @RankCircuits.Cash.Proof.right1 ℝ _ q602 q662 q575 q657 q676 q675 (@RankCircuits.Cash.Proof.aj ℝ q4 q602 q657)
                                have q678 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q671 q677 (@RankCircuits.Cash.Proof.aj ℝ _ _ q676)
                                have q679 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q375 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q680 := @RankCircuits.Cash.Proof.right1 ℝ _ q616 q640 q376 RankCircuits.Cash.Proof.z q616 q679 (@RankCircuits.Cash.Proof.azr ℝ q4 q616)
                                have q681 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 345129881215736, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q616
                                have q682 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q680 q681
                                have q683 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                  ⟨2990322591871514902273, 0, 31887499999⟩ RankCircuits.Cash.Proof.eps) q668) q676) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 345129881215736, 2550⟩ (RankCircuits.Cash.Proof.pre
                                  (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q616)
                                have q684 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q678 q682 q683
                                have q686 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q169
                                have q687 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q52 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q688 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q52 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                let q689 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q169) 1 RankCircuits.Cash.Proof.eps
                                let q690 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q689
                                have q691 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q688 (@RankCircuits.Cash.Proof.azl ℝ q4 q690)
                                have q692 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q56 q686 q165 q687 q691
                                have q693 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q689 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q694 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q688 q693 q18
                                have q695 := RankCircuits.Cash.L.negD _ _ 4 q694 (RankCircuits.Cash.L.packD _ _ q692)
                                have q696 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q52) rfl
                                have q697 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q689) rfl
                                have q698 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q696 q697 (@RankCircuits.Cash.Proof.aj ℝ _ q115 _)
                                have q699 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q581 q698 q695
                                have q700 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q115 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q689)) RankCircuits.Cash.Proof.Kind.eq q699
                                have q701 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 196, 0⟩) (⟨0, 196, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q52) rfl
                                have q702 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 196, 0⟩) (⟨98, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q689) rfl
                                have q703 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q701 q702 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                have q704 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨196, 0, 0⟩) rfl
                                have q705 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨196, 0, 0⟩) (⟨196, 0, 0⟩) q133 rfl
                                have q706 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 124388, 17856⟩) (⟨196, 0, 0⟩) (⟨0, 3482864, 2550⟩) q23 rfl
                                have q707 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q705 q706 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                have q708 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q138 q704 q707
                                let q709 := RankCircuits.Cash.Proof.leaf ⟨0, 196, 0⟩ q52
                                have q710 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨196, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q709
                                let q711 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨196, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q709
                                have q712 := @RankCircuits.Cash.Proof.aj ℝ q4 q711 (RankCircuits.Cash.Proof.leaf ⟨0, 3482864, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                have q713 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q710 q712
                                let q714 := RankCircuits.Cash.Proof.leaf ⟨98, 0, 0⟩ q689
                                have q715 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q711 (RankCircuits.Cash.Proof.leaf ⟨0, 3482864, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                  (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q714
                                have q716 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q713 q715
                                have q717 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q708 (RankCircuits.Cash.Proof.heqMul _ _ _ q700 q703) q716
                                have q718 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨196, 0, 0⟩) (⟨0, 588, 0⟩) q23 rfl
                                have q719 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨196, 0, 0⟩) (⟨0, 196, 0⟩) q133 rfl
                                have q720 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨196, 0, 0⟩) (⟨196, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q52) rfl
                                have q721 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q719 q720 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                let q722 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 196, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨196, 0, 0⟩ q52)
                                have q723 := @RankCircuits.Cash.Proof.aj ℝ q4 q722 (RankCircuits.Cash.Proof.leaf ⟨0, 588, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                have q724 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q721 q718 q723
                                have q725 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q144 q704 q724
                                have q726 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                                have q727 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                have q728 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                have q729 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q727 q728
                                have q730 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q7 q729)
                                have q731 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q727 q181 q18
                                have q732 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q35 rfl
                                have q733 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q23 rfl
                                have q734 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q732 q733 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                have q735 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q726 q734 (RankCircuits.Cash.L.negD _ _ 1 q731 q730)
                                have q736 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                  (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                have q737 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q98 q736 q18
                                have q738 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                                  (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                                  (RankCircuits.Cash.L.negD _ _ _ q737 q735)
                                have q739 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2990322591903402402273, 0, 31887499999⟩) rfl
                                have q740 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2990322591903402402273, 0, 31887499999⟩) (⟨0, 2990322591903402402273, 31887499999⟩) q35 rfl
                                have q741 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨2990322591903402402273, 0, 31887499999⟩) (⟨345129886198588, 0, 2550⟩) q23 rfl
                                have q742 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q740 q741 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                have q743 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q738 q739 q742
                                have q744 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                  (⟨0, 588, 0⟩) (⟨345129886198588, 0, 2550⟩) (⟨345129884698600, 0, 2550⟩) rfl
                                have q745 := @RankCircuits.Cash.Proof.aj ℝ q4 q722 (RankCircuits.Cash.Proof.leaf ⟨345129884698600, 0, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                have q746 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q744 q745
                                have q747 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 2990322591903402402273, 31887499999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q722
                                  (RankCircuits.Cash.Proof.leaf ⟨345129884698600, 0, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                have q748 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q746 q747
                                have q749 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q725 q743 q748
                                have q750 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                  (⟨0, 3482864, 2550⟩) (⟨345129884698600, 0, 2550⟩) (⟨345129881215736, 0, 2550⟩) rfl
                                have q751 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                  (⟨196, 0, 0⟩) (⟨0, 196, 0⟩) rfl
                                have q752 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q52 (⟨0, 196, 0⟩) (⟨196, 0, 0⟩) rfl
                                have q753 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q751 q752 q18
                                have q754 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨345129881215736, 0, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                have q755 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q753 q750 q754
                                have q756 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨345129881215736, 0, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q714
                                have q757 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q755 q756
                                have q758 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 2990322591903402402273, 31887499999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                  ⟨345129881215736, 0, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q714)
                                have q759 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q757 q758
                                have q760 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q717 q749 q759
                                let q762 := RankCircuits.Cash.Proof.pre e.s 1 q168
                                let q763 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q762
                                let q764 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q763) 1 RankCircuits.Cash.Proof.eps
                                let q765 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q764
                                let q766 := RankCircuits.Cash.Proof.node q650 (RankCircuits.Cash.Proof.node q765 q690)
                                have q767 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q763
                                have q768 := RankCircuits.Cash.Proof.preR e.s _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q168)
                                have q769 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q768 rfl
                                have q770 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q619 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q771 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q689 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                let q772 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q764
                                have q773 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q771 (@RankCircuits.Cash.Proof.azr ℝ q4 q772)
                                have q774 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q770 q773 (@RankCircuits.Cash.Proof.azl ℝ q4 q772)
                                have q775 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q686 q622 q767 q769 (@RankCircuits.Cash.Proof.ajs ℝ q4 q690 q650) q774
                                have q779 := fun (q777 : RankCircuits.Cash.L.D q169 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q165 _ _ _ (RankCircuits.Cash.L.refute _ _ q119) (RankCircuits.Cash.L.refute _ _ q119) q777 rfl
                                have q781 := fun (q776 : RankCircuits.Cash.L.D q763 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q769 _ 1 _ (RankCircuits.Cash.L.refute _ _ q779) (RankCircuits.Cash.L.packD _ _ q271) q776 rfl
                                have q782 := @RankCircuits.Cash.L.weaken ℝ _ q763 1 3 rfl (RankCircuits.Cash.L.refute _ _ q781)
                                have q783 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q619 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q784 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q764 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q785 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q784 q693 q18
                                have q786 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q783 q785 q18
                                have q788 := fun (q761 : RankCircuits.Cash.L.D q766 3) => RankCircuits.Cash.L.orClash _ _ _ _ q775 q782 (RankCircuits.Cash.L.negD _ _ _ q786 q761)
                                have q789 := @RankCircuits.Cash.L.unpackD ℝ q4 q766 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q788)
                                have q790 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 98, 0⟩) (⟨0, 98, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q619) rfl
                                have q791 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 98, 0⟩) (⟨98, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q764) rfl
                                have q792 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 98, 0⟩) (⟨0, 98, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q689) rfl
                                have q793 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q791 q792 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                let q794 := RankCircuits.Cash.Proof.leaf ⟨0, 98, 0⟩ q689
                                have q795 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 98, 0⟩ q619) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨98, 0, 0⟩ q764) q794)
                                have q796 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q790 q793 q795
                                let q797 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 24 RankCircuits.Cash.Proof.eps)
                                have q798 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q797
                                have q799 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q586 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q800 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q586 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                let q801 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q797) 1 RankCircuits.Cash.Proof.eps
                                let q802 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q801
                                have q803 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q800 (@RankCircuits.Cash.Proof.azl ℝ q4 q802)
                                have q804 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q583 q798 q415 q799 q803
                                have q805 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q801 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q806 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q800 q805 q18
                                have q807 := RankCircuits.Cash.L.negD _ _ 4 q806 (RankCircuits.Cash.L.packD _ _ q804)
                                have q808 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q586) rfl
                                have q809 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q801) rfl
                                have q810 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q808 q809 (@RankCircuits.Cash.Proof.aj ℝ _ q587 _)
                                have q811 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q581 q810 q807
                                have q812 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q587 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q801)) RankCircuits.Cash.Proof.Kind.eq q811
                                have q813 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q586) rfl
                                have q814 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨8, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q801) rfl
                                have q815 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q813 q814 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                have q816 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q764 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q818 := @RankCircuits.Cash.L.linkOne ℝ q4 RankCircuits.Cash.L.Rules.realLaw
                                have q819 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q150 (@RankCircuits.Cash.Proof.azl ℝ q4 q763)
                                have q820 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q85) q165
                                have q821 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q820 (@RankCircuits.Cash.Proof.normAtom ℝ q4 e.s) q769
                                have q822 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q762 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                let q823 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q762
                                have q824 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Nat.cast e.d ^ 2 * e.s) q763 q823 q821 q822
                                have q825 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q823
                                have q826 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q824 q825
                                have q827 := And.left (And.right (And.right (Env.Valid.scales v)))
                                have q828 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q826 q827
                                have q829 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q762 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q830 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q823 (RankCircuits.Cash.Proof.leaf
                                  ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q763 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q98 q829 q18
                                have q831 := RankCircuits.Cash.L.negD _ _ 5 q830 (RankCircuits.Cash.L.packD _ _ q828)
                                have q833 := fun (q817 : RankCircuits.Cash.L.D q772 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q767 q818 q819 (@RankCircuits.Cash.Proof.azr ℝ q4 q772) _ _ 6 _
                                  (RankCircuits.Cash.L.refute _ _ q781) q192 q831 q817 rfl
                                have q834 := RankCircuits.Cash.L.negD _ _ _ q816 (RankCircuits.Cash.L.refute _ _ q833)
                                have q835 := @RankCircuits.Cash.L.unpackD ℝ q4 q765 RankCircuits.Cash.Proof.Kind.ge q834
                                have q836 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨98, 0, 0⟩) rfl
                                have q837 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨98, 0, 0⟩) (⟨0, 98, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q764) rfl
                                have q838 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q835 q836 q837
                                let q840 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q606
                                let q841 := RankCircuits.Cash.Proof.node q650 (RankCircuits.Cash.Proof.node q802 q840)
                                have q842 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q801 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                let q843 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q606
                                have q844 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q842 (@RankCircuits.Cash.Proof.azl ℝ q4 q843)
                                have q845 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q770 q844 (@RankCircuits.Cash.Proof.azl ℝ q4 q843)
                                have q846 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q798 q622 q605 q417 (@RankCircuits.Cash.Proof.ajs ℝ q4 q802 q650) q845
                                have q851 := fun (q849 : RankCircuits.Cash.L.D q582 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q413 _ _ _ (RankCircuits.Cash.L.refute _ _ q324) (RankCircuits.Cash.L.refute _ _ q324) q849 rfl
                                have q853 := fun (q848 : RankCircuits.Cash.L.D q797 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q415 _ _ _ (RankCircuits.Cash.L.refute _ _ q851) (RankCircuits.Cash.L.refute _ _ q851) q848 rfl
                                have q855 := fun (q847 : RankCircuits.Cash.L.D q604 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q417 _ 1 _ (RankCircuits.Cash.L.refute _ _ q853) (RankCircuits.Cash.L.packD _ _ q271) q847 rfl
                                have q856 := @RankCircuits.Cash.L.weaken ℝ _ q604 1 3 rfl (RankCircuits.Cash.L.refute _ _ q855)
                                have q857 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q606 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q858 := @RankCircuits.Cash.Proof.both ℝ _ q802 q840 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q801) q843 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q805 q857 q18
                                have q859 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q783 q858 q18
                                have q861 := fun (q839 : RankCircuits.Cash.L.D q841 3) => RankCircuits.Cash.L.orClash _ _ _ _ q846 q856 (RankCircuits.Cash.L.negD _ _ _ q859 q839)
                                have q862 := @RankCircuits.Cash.L.unpackD ℝ q4 q841 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q861)
                                have q863 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q619) rfl
                                have q864 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q801) rfl
                                have q865 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q606) rfl
                                let q866 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q801
                                let q867 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q606
                                have q868 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q864 q865 (@RankCircuits.Cash.Proof.aj ℝ q4 q866 q867)
                                let q869 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q619
                                have q870 := @RankCircuits.Cash.Proof.aj ℝ q4 q869 (RankCircuits.Cash.Proof.node q866 q867)
                                have q871 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q863 q868 q870
                                have q872 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q838 (RankCircuits.Cash.Proof.heqMul _ _ _ q862 q871) (@RankCircuits.Cash.Proof.right1 ℝ _ q869 _ _ _ _
                                  (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ q869 _))
                                let q873 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q586
                                have q874 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q801 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                have q875 := @RankCircuits.Cash.Proof.right0 ℝ _ q866 q867 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q801) RankCircuits.Cash.Proof.z q867 q874 (@RankCircuits.Cash.Proof.azl ℝ q4 q867)
                                let q876 := RankCircuits.Cash.Proof.leaf ⟨0, 98, 0⟩ q764
                                have q877 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q875 (@RankCircuits.Cash.Proof.aj ℝ q4 q876 q867)
                                have q878 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q873 q869) (RankCircuits.Cash.Proof.node q876 q867)
                                have q879 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q873 q869) q877 q878
                                have q880 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q812 q815) q872 q879
                                have q881 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q619 (⟨0, 98, 0⟩) (⟨4, 0, 0⟩) (⟨0, 94, 0⟩) rfl
                                let q882 := RankCircuits.Cash.Proof.leaf ⟨0, 94, 0⟩ q619
                                have q883 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q881 (@RankCircuits.Cash.Proof.aj ℝ q4 q873 q882)
                                have q884 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q764 (⟨98, 0, 0⟩) (⟨0, 98, 0⟩) rfl
                                let q885 := RankCircuits.Cash.Proof.node q794 q867
                                have q886 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q884 (@RankCircuits.Cash.Proof.aj ℝ q4 q794 q867) (@RankCircuits.Cash.Proof.azl ℝ q4 q885)
                                let q887 := RankCircuits.Cash.Proof.node q873 q882
                                have q888 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q883 q886 (@RankCircuits.Cash.Proof.aj ℝ q4 q887 q885)
                                have q889 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q789 q796) q880 q888
                                have q890 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 2990322591903402402273, 31887499999⟩ RankCircuits.Cash.Proof.eps) q887
                                have q891 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q689 (⟨98, 0, 0⟩) (⟨0, 98, 0⟩) rfl
                                have q892 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q891 (@RankCircuits.Cash.Proof.azl ℝ q4 q867)
                                have q893 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨345129881215736, 0, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q867
                                have q894 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q892 q893
                                have q895 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2990322591903402402273, 31887499999⟩ RankCircuits.Cash.Proof.eps) q887)
                                  (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨345129881215736, 0, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q867)
                                have q896 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q890 q894 q895
                                have q897 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q760 q889 q896
                                have q898 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q586 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                have q899 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q619 (⟨94, 0, 0⟩) (⟨0, 94, 0⟩) rfl
                                have q900 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q898 q899 q18
                                have q901 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨2990322591871514902273, 0, 31887499999⟩) (⟨0, 2990322591903402402273, 31887499999⟩) (⟨0, 1, 0⟩) rfl
                                have q902 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q668
                                let q903 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q668
                                have q904 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨2990322591871514902273, 0, 31887499999⟩ RankCircuits.Cash.Proof.eps) q668 (RankCircuits.Cash.Proof.leaf
                                  ⟨0, 2990322591903402402273, 31887499999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q903 q901 q902
                                have q905 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q904 q900 (@RankCircuits.Cash.Proof.azr ℝ q4 q903)
                                have q906 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                  (⟨0, 345129881215736, 2550⟩) (⟨345129881215736, 0, 2550⟩) rfl
                                have q907 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q606 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                have q908 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 345129881215736, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q616 (RankCircuits.Cash.Proof.leaf ⟨345129881215736, 0, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                  (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q867 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q906 q907 q18
                                have q909 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q905 q908 (@RankCircuits.Cash.Proof.azr ℝ q4 q903)
                                have q912 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q373 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q913 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q556 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q914 := @RankCircuits.Cash.Proof.both ℝ _ q374 q563 q455 q557 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q912 q913 q18
                                let q915 := RankCircuits.Cash.Proof.node q455 q557
                                have q916 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q668 (RankCircuits.Cash.Proof.leaf
                                  ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q915 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q150 q914 q18
                                have q917 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q215) (@Eq.refl Bool true)
                                have q918 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre e.s 8 RankCircuits.Cash.Proof.eps)
                                have q919 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨36, 0, 0⟩) (⟨4, 0, 0⟩) (⟨144, 0, 0⟩) q918 rfl
                                have q920 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre e.s 200 RankCircuits.Cash.Proof.eps)
                                have q921 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) q920 rfl
                                have q922 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q919 q921 (@RankCircuits.Cash.Proof.aj ℝ q4 q208 q474)
                                have q923 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q215) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨36, 0, 0⟩
                                  (RankCircuits.Cash.Proof.pre e.s 8 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 3⟩ (RankCircuits.Cash.Proof.pre e.s 200 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf
                                  ⟨4, 0, 0⟩ RankCircuits.Cash.Proof.eps) q512 q518 q519 q917 q922 (@RankCircuits.Cash.Proof.aj ℝ q4 q512 q518)
                                have q924 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q223) rfl
                                have q925 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre e.s 8 q168)
                                have q926 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q925 (@Eq.refl Bool true)
                                have q927 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q926 q924 (@RankCircuits.Cash.Proof.aj ℝ q4 q214 q509)
                                have q928 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q923 q927 (@RankCircuits.Cash.Proof.aj ℝ q4 q519 q513)
                                have q929 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨4, 0, 0⟩) (⟨24, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q205) rfl
                                have q930 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨12, 0, 0⟩) (⟨4, 0, 0⟩) (⟨48, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q203) (@Eq.refl Bool true)
                                have q931 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ q205) (RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ q203) (RankCircuits.Cash.Proof.leaf
                                  ⟨4, 0, 0⟩ RankCircuits.Cash.Proof.eps) q523 q239 q527 q929 q930 (@RankCircuits.Cash.Proof.aj ℝ q4 q523 q239)
                                have q932 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q928 q931 q529
                                have q933 := RankCircuits.Cash.L.posScaleD _ _ _ _ q69 q932 (@RankCircuits.Cash.L.topD ℝ _ _)
                                have q934 := @RankCircuits.Cash.Proof.left0 ℝ _ q455 q557 q374 RankCircuits.Cash.Proof.z q557 q465 (@RankCircuits.Cash.Proof.azl ℝ q4 q557)
                                have q935 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q915 (RankCircuits.Cash.Proof.leaf
                                  ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q374 RankCircuits.Cash.Proof.z q557 q557 q98 q934 (@RankCircuits.Cash.Proof.azl ℝ q4 q557)
                                have q936 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q369 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q937 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q936 (@RankCircuits.Cash.Proof.azr ℝ q4 q252)
                                have q938 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q937 (@RankCircuits.Cash.Proof.aj ℝ q4 q252 q253)
                                have q939 := RankCircuits.Cash.L.posScaleD _ _ _ _ q244 q254 (@RankCircuits.Cash.L.topD ℝ _ _)
                                let q945 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q440) 1 RankCircuits.Cash.Proof.eps
                                let q946 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q945
                                let q947 := RankCircuits.Cash.Proof.node q359 q946
                                let q948 := RankCircuits.Cash.Proof.node q51 q947
                                have q949 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q440
                                have q950 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q945 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                let q951 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q945
                                have q952 := @RankCircuits.Cash.Proof.left1 ℝ _ q353 q951 q946 RankCircuits.Cash.Proof.z q353 q950 (@RankCircuits.Cash.Proof.azr ℝ q4 q353)
                                have q953 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q152 q952 (@RankCircuits.Cash.Proof.azl ℝ q4 q353)
                                have q954 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q55 q949 q347 q441 (@RankCircuits.Cash.Proof.aj ℝ q4 q51 q946) q953
                                have q955 := @RankCircuits.Cash.L.weaken ℝ _ q261 1 3 rfl (RankCircuits.Cash.L.refute _ _ q281)
                                have q956 := RankCircuits.Cash.L.posScaleD _ _ _ _ q244 q366 q955
                                have q957 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q958 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q945 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q959 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q357 q958 q18
                                have q960 := @RankCircuits.Cash.Proof.both ℝ _ q51 q947 q146 (RankCircuits.Cash.Proof.node q353 q951) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q957 q959 q18
                                have q962 := fun (q944 : RankCircuits.Cash.L.D q948 3) => RankCircuits.Cash.L.orClash _ _ _ _ q954 q956 (RankCircuits.Cash.L.negD _ _ _ q960 q944)
                                have q963 := @RankCircuits.Cash.L.unpackD ℝ q4 q948 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q962)
                                have q965 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨52697694825699588921, 0, 44642499999⟩) rfl
                                have q966 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨52697694825699588921, 0, 44642499999⟩) (⟨52697694825699588921, 0, 44642499999⟩) q35 rfl
                                have q967 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨52697694825699588921, 0, 44642499999⟩) (⟨0, 30410680782360, 17856⟩) q23 rfl
                                have q968 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q966 q967 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                have q969 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q40 q965 q968
                                have q970 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨52697694825699588921, 0, 44642499999⟩) (⟨1, 0, 0⟩) (⟨52697694870342088921, 0, 44642499999⟩) rfl
                                let q971 := RankCircuits.Cash.Proof.node q458 q51
                                have q972 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨52697694870342088921, 0, 44642499999⟩ RankCircuits.Cash.Proof.eps) q971
                                have q973 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q970 q972
                                have q974 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 30410680782360, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q359
                                let q975 := RankCircuits.Cash.Proof.node q359 (RankCircuits.Cash.Proof.leaf ⟨0, 30410680782360, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                let q976 := RankCircuits.Cash.Proof.node q946 q376
                                have q977 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q974 (@RankCircuits.Cash.Proof.aj ℝ q4 q975 q976)
                                let q978 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨52697694870342088921, 0, 44642499999⟩ RankCircuits.Cash.Proof.eps) q971
                                have q979 := @RankCircuits.Cash.Proof.aj ℝ q4 q978 (RankCircuits.Cash.Proof.node q975 q976)
                                have q980 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q973 q977 q979
                                let q983 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q256) 1 RankCircuits.Cash.Proof.eps
                                let q984 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q983
                                let q985 := RankCircuits.Cash.Proof.node q984 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q951)
                                have q986 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q256
                                have q987 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q984
                                have q988 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q983 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q989 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q946 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q946 q32 (@RankCircuits.Cash.Proof.azl ℝ q4 q946)
                                have q990 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q988 q989 (@RankCircuits.Cash.Proof.azl ℝ q4 q946)
                                have q991 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q7 q986 q949 q436 q987 q990
                                have q992 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q245) rfl
                                have q993 := @RankCircuits.Cash.L.weaken ℝ _ q256 1 3 rfl (RankCircuits.Cash.L.refute _ _ q275)
                                have q994 := RankCircuits.Cash.L.posScaleD _ _ _ _ q9 q992 q993
                                have q996 := fun (q982 : RankCircuits.Cash.L.D q985 3) => RankCircuits.Cash.L.orClash _ _ _ _ q991 q994 (@RankCircuits.Cash.L.negD ℝ _ q985 _ 3 (@RankCircuits.Cash.Proof.both ℝ _ q984 _ _ _ _ _ _
                                  (@RankCircuits.Cash.Proof.cLeaf ℝ _ q983 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.both ℝ _ _ q951 _ q946 _ _ _ q181 q950 q18) q18) q982)
                                have q997 := @RankCircuits.Cash.L.unpackD ℝ q4 q985 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q996)
                                have q998 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q619) rfl
                                have q999 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q375) rfl
                                have q1000 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q998 q999 (@RankCircuits.Cash.Proof.aj ℝ _ _ q376)
                                let q1001 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q619
                                let q1002 := RankCircuits.Cash.Proof.node q951 q376
                                have q1003 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1002
                                have q1004 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q951 q376) q1003
                                let q1005 := RankCircuits.Cash.Proof.node q984 q1001
                                have q1006 := @RankCircuits.Cash.Proof.aj ℝ q4 q1005 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1002)
                                have q1007 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q984 q1001) q1004 q1006
                                have q1008 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q997 (RankCircuits.Cash.Proof.heqMul _ _ _ q651 q1000) q1007
                                have q1009 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                  (⟨0, 30410680782360, 17856⟩) (⟨1, 0, 0⟩) (⟨0, 30410680764503, 17856⟩) rfl
                                have q1010 := @RankCircuits.Cash.Proof.aj ℝ q4 q359 (RankCircuits.Cash.Proof.leaf ⟨0, 30410680764503, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                have q1011 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1009 q1010
                                have q1012 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q375 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                have q1013 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q958 q1012 (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                let q1014 := RankCircuits.Cash.Proof.node q359 (RankCircuits.Cash.Proof.leaf ⟨0, 30410680764503, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                let q1015 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q375
                                have q1016 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1011 q1013 (@RankCircuits.Cash.Proof.aj ℝ q4 q1014 q1015)
                                have q1017 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q978 q1005) (RankCircuits.Cash.Proof.node q1014 q1015)
                                have q1018 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q978 q1005) q1016 q1017
                                have q1020 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) q133 rfl
                                have q1021 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 124388, 17856⟩) (⟨3, 0, 0⟩) (⟨0, 373164, 17856⟩) q23 rfl
                                have q1022 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1020 q1021 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                have q1023 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q138 q8 q1022
                                have q1024 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q52) rfl
                                have q1025 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q689) rfl
                                have q1026 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1024 q1025 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                let q1027 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q52
                                have q1028 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1027
                                let q1029 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1027
                                have q1030 := @RankCircuits.Cash.Proof.aj ℝ q4 q1029 (RankCircuits.Cash.Proof.leaf ⟨0, 373164, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                have q1031 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1028 q1030
                                let q1032 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q689
                                have q1033 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1029 (RankCircuits.Cash.Proof.leaf ⟨0, 373164, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                  (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q1032
                                have q1034 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1031 q1033
                                have q1035 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q1023 (RankCircuits.Cash.Proof.heqMul _ _ _ q700 q1026) q1034
                                have q1036 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) (⟨0, 9, 0⟩) q23 rfl
                                have q1037 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) q133 rfl
                                have q1038 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q52) rfl
                                have q1039 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1037 q1038 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                have q1040 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ q52)) (RankCircuits.Cash.Proof.leaf ⟨0, 9, 0⟩ (RankCircuits.Cash.Proof.pre
                                  (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                have q1041 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1039 q1036 q1040
                                have q1042 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q144 q8 q1041
                                have q1044 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨52697694959627088921, 0, 44642499999⟩) rfl
                                have q1045 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨52697694959627088921, 0, 44642499999⟩) (⟨0, 52697694959627088921, 44642499999⟩) q35 rfl
                                have q1046 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨52697694959627088921, 0, 44642499999⟩) (⟨30410681298380, 0, 17856⟩) q23 rfl
                                have q1047 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1045 q1046 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                have q1048 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q738 q1044 q1047
                                have q1049 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 52697694959627088921, 44642499999⟩) (⟨0, 52697694914984588921, 44642499999⟩) rfl
                                have q1050 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 52697694914984588921, 44642499999⟩ RankCircuits.Cash.Proof.eps) q146
                                let q1051 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 52697694914984588921, 44642499999⟩ RankCircuits.Cash.Proof.eps) q146
                                have q1052 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q146 (RankCircuits.Cash.Proof.leaf
                                  ⟨0, 52697694959627088921, 44642499999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 52697694914984588921, 44642499999⟩ RankCircuits.Cash.Proof.eps) q1051 q1049 q1050
                                have q1053 := @RankCircuits.Cash.Proof.aj ℝ q4 q115 (RankCircuits.Cash.Proof.leaf ⟨30410681298380, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                have q1054 := @RankCircuits.Cash.Proof.aj ℝ q4 q1051 (RankCircuits.Cash.Proof.node q115 (RankCircuits.Cash.Proof.leaf ⟨30410681298380, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                  (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                have q1055 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1052 q1053 q1054
                                have q1057 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                  (⟨0, 9, 0⟩) (⟨30410681298380, 0, 17856⟩) (⟨30410681137667, 0, 17856⟩) rfl
                                have q1058 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q52 (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                let q1059 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q52
                                have q1060 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1059
                                have q1061 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1058 q1060
                                let q1062 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1059
                                have q1063 := @RankCircuits.Cash.Proof.aj ℝ q4 q1062 (RankCircuits.Cash.Proof.leaf ⟨30410681137667, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                have q1064 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1061 q1057 q1063
                                have q1065 := @RankCircuits.Cash.Proof.aj ℝ q4 q1051 (RankCircuits.Cash.Proof.node q1062 (RankCircuits.Cash.Proof.leaf ⟨30410681137667, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                  (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                have q1066 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1064 q1065
                                have q1068 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                  (⟨0, 373164, 17856⟩) (⟨30410681137667, 0, 17856⟩) (⟨30410680764503, 0, 17856⟩) rfl
                                have q1069 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                  (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                                have q1070 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q52 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                have q1071 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1069 q1070 q18
                                have q1072 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨30410680764503, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                have q1073 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1071 q1068 q1072
                                have q1074 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨30410680764503, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1032
                                have q1075 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1073 q1074
                                have q1076 := @RankCircuits.Cash.Proof.aj ℝ q4 q1051 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨30410680764503, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                  (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1032)
                                have q1077 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1075 q1076
                                have q1079 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q619) rfl
                                have q1080 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q764) rfl
                                have q1081 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q689) rfl
                                have q1082 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1080 q1081 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                let q1083 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q619
                                let q1084 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q764
                                let q1085 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q689
                                have q1086 := @RankCircuits.Cash.Proof.aj ℝ q4 q1083 (RankCircuits.Cash.Proof.node q1084 q1085)
                                have q1087 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1079 q1082 q1086
                                have q1088 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q764) rfl
                                have q1089 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q835 q9 q1088
                                have q1090 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q764 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                have q1091 := @RankCircuits.Cash.Proof.left0 ℝ _ q1084 q1085 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q764) RankCircuits.Cash.Proof.z q1085 q1090 (@RankCircuits.Cash.Proof.azl ℝ q4 q1085)
                                have q1092 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1091 (@RankCircuits.Cash.Proof.aj ℝ q4 q1083 q1085)
                                have q1093 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q789 q1087) q1089 q1092
                                have q1094 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q375 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q1095 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q375 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                let q1096 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q375
                                have q1097 := @RankCircuits.Cash.Proof.left1 ℝ _ q984 q1015 q1096 RankCircuits.Cash.Proof.z q984 q1095 (@RankCircuits.Cash.Proof.azr ℝ q4 q984)
                                have q1098 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q379 q986 q263 q1094 q1097
                                have q1099 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1098)
                                have q1100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q983) (@Eq.refl Bool true)
                                have q1101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q375) rfl
                                let q1102 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q983
                                have q1103 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1100 q1101 (@RankCircuits.Cash.Proof.aj ℝ q4 q1102 q1096)
                                have q1104 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q1093 (RankCircuits.Cash.Proof.heqMul _ _ _ q1099 q1103) (@RankCircuits.Cash.Proof.both ℝ _ q1083 q1085 q1102 q1096 _ _ _
                                  (@RankCircuits.Cash.Proof.ajs ℝ _ q1083 q1102) (@RankCircuits.Cash.Proof.aj ℝ _ q1085 q1096) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                let q1105 := RankCircuits.Cash.Proof.node q1102 q1083
                                have q1106 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q689 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                have q1107 := @RankCircuits.Cash.Proof.right0 ℝ _ q1085 q1096 q1032 RankCircuits.Cash.Proof.z q1096 q1106 (@RankCircuits.Cash.Proof.azl ℝ q4 q1096)
                                have q1108 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨30410680764503, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1096
                                have q1109 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1107 q1108
                                have q1110 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1051 q1105) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨30410680764503, 0, 17856⟩ (RankCircuits.Cash.Proof.pre
                                  (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1096)
                                have q1111 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1051 q1105) q1109 q1110
                                have q1113 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q983 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q1114 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q619 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                have q1115 := @RankCircuits.Cash.Proof.both ℝ _ q984 q1001 q1102 q1083 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1113 q1114 q18
                                have q1116 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨52697694870342088921, 0, 44642499999⟩) (⟨0, 52697694914984588921, 44642499999⟩) (⟨0, 1, 0⟩) rfl
                                have q1117 := @RankCircuits.Cash.Proof.left1 ℝ _ q458 q51 q146 RankCircuits.Cash.Proof.z q458 q957 (@RankCircuits.Cash.Proof.azr ℝ q4 q458)
                                have q1118 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q458
                                let q1119 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q458
                                have q1120 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨52697694870342088921, 0, 44642499999⟩ RankCircuits.Cash.Proof.eps) q971 (RankCircuits.Cash.Proof.leaf
                                  ⟨0, 52697694914984588921, 44642499999⟩ RankCircuits.Cash.Proof.eps) q146 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q458 q1119 q1116 q1117 q1118
                                have q1121 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1120 q1115 (@RankCircuits.Cash.Proof.azr ℝ q4 q1119)
                                have q1122 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                  (⟨0, 30410680764503, 17856⟩) (⟨30410680764503, 0, 17856⟩) rfl
                                have q1123 := @RankCircuits.Cash.Proof.left1 ℝ _ q359 (RankCircuits.Cash.Proof.leaf ⟨0, 30410680764503, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨30410680764503, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                  (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q359 q1122 (@RankCircuits.Cash.Proof.azr ℝ q4 q359)
                                have q1124 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1123 q1095 (@RankCircuits.Cash.Proof.azr ℝ q4 q359)
                                have q1125 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1121 q1124 (@RankCircuits.Cash.Proof.aj ℝ q4 q1119 q359)
                                have q1128 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q457 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                let q1129 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q457
                                have q1130 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q458 (RankCircuits.Cash.Proof.leaf
                                  ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q1129 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q150 q1128 q18
                                have q1131 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1130 q357 q18
                                have q1132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q541) rfl
                                have q1133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 64, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q538) rfl
                                let q1134 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q541
                                let q1135 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q538
                                have q1136 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1132 q1133 (@RankCircuits.Cash.Proof.aj ℝ q4 q1134 q1135)
                                let q1137 := RankCircuits.Cash.Proof.node q374 q1134
                                have q1138 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q374 q1134) (@RankCircuits.Cash.Proof.aj ℝ q4 q1137 q1135)
                                have q1139 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1137 q1135) q376
                                have q1140 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1138 q1139
                                have q1142 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q298
                                have q1143 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q295
                                let q1144 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q298) 1 RankCircuits.Cash.Proof.eps
                                have q1145 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1144 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q1146 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1144 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                let q1147 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q295) 1 RankCircuits.Cash.Proof.eps
                                let q1148 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1147
                                have q1149 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1146 (@RankCircuits.Cash.Proof.azr ℝ q4 q1148)
                                have q1150 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1142 q1143 q296 q1145 q1149
                                have q1151 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1150)
                                have q1152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1147) (@Eq.refl Bool true)
                                have q1153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1144) (@Eq.refl Bool true)
                                let q1154 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q1147
                                let q1155 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q1144
                                have q1156 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1152 q1153 (@RankCircuits.Cash.Proof.aj ℝ q4 q1154 q1155)
                                let q1157 := RankCircuits.Cash.Proof.node q458 q1154
                                have q1158 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q458 q1154) (@RankCircuits.Cash.Proof.aj ℝ q4 q455 q1157)
                                let q1159 := RankCircuits.Cash.Proof.node q455 q1157
                                have q1160 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q1159
                                have q1161 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1158 q1160
                                have q1162 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q1159) q1155
                                have q1163 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1161 q1162
                                have q1165 := @RankCircuits.Cash.Proof.left0 ℝ _ q374 q1134 q455 RankCircuits.Cash.Proof.z q1134 q912 (@RankCircuits.Cash.Proof.azl ℝ q4 q1134)
                                let q1166 := RankCircuits.Cash.Proof.node q1134 q1157
                                have q1167 := @RankCircuits.Cash.Proof.right0 ℝ _ q455 q1157 q1137 q1134 q1166 q1165 (@RankCircuits.Cash.Proof.aj ℝ q4 q1134 q1157)
                                have q1168 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q1166
                                have q1169 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1167 q1168
                                have q1170 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q1166) (RankCircuits.Cash.Proof.node q1155 q1135)
                                have q1171 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1169 (@RankCircuits.Cash.Proof.ajs ℝ q4 q1135 q1155) q1170
                                have q1172 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1171 (@RankCircuits.Cash.Proof.aj ℝ _ _ q376)
                                let q1175 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q313) 1 RankCircuits.Cash.Proof.eps
                                let q1176 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1175
                                let q1177 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q542 q1176) q650
                                have q1178 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q313
                                have q1179 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q541 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                let q1180 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1175
                                have q1181 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1179 (@RankCircuits.Cash.Proof.azl ℝ q4 q1180)
                                have q1182 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1181 q770 (@RankCircuits.Cash.Proof.azr ℝ q4 q1180)
                                have q1183 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q537 q622 q1178 q314 (@RankCircuits.Cash.Proof.aj ℝ q4 q542 q650) q1182
                                have q1184 := @RankCircuits.Cash.L.weaken ℝ _ q313 1 3 rfl (RankCircuits.Cash.L.refute _ _ q326)
                                have q1185 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q541 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q1186 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1175 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q1187 := @RankCircuits.Cash.Proof.both ℝ _ q542 q1176 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q541) q1180 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1185 q1186 q18
                                have q1188 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1187 q783 q18
                                have q1190 := fun (q1174 : RankCircuits.Cash.L.D q1177 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1183 q1184 (RankCircuits.Cash.L.negD _ _ _ q1188 q1174)
                                have q1191 := @RankCircuits.Cash.L.unpackD ℝ q4 q1177 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1190)
                                have q1192 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q619) rfl
                                have q1193 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q541) rfl
                                have q1194 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1175) rfl
                                let q1195 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q541
                                let q1196 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q1175
                                have q1197 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1193 q1194 (@RankCircuits.Cash.Proof.aj ℝ q4 q1195 q1196)
                                let q1198 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q619
                                have q1199 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1195 q1196) q1198
                                have q1200 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1197 q1192 q1199
                                have q1201 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q541 (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) rfl
                                have q1202 := @RankCircuits.Cash.Proof.left0 ℝ _ q1134 q1157 q1195 RankCircuits.Cash.Proof.z q1157 q1201 (@RankCircuits.Cash.Proof.azl ℝ q4 q1157)
                                let q1203 := RankCircuits.Cash.Proof.node q1157 q1196
                                have q1204 := @RankCircuits.Cash.Proof.right0 ℝ _ q1195 q1196 q1166 q1157 q1203 q1202 (@RankCircuits.Cash.Proof.aj ℝ q4 q1157 q1196)
                                have q1205 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q1203
                                have q1206 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1204 q1205
                                let q1207 := RankCircuits.Cash.Proof.node q1135 q1198
                                have q1208 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1135 q1198) (@RankCircuits.Cash.Proof.aj ℝ q4 q1155 q1207)
                                let q1209 := RankCircuits.Cash.Proof.node q1155 q1207
                                have q1210 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q1203) q1209
                                have q1211 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1206 q1208 q1210
                                have q1212 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1211 (@RankCircuits.Cash.Proof.aj ℝ _ _ q376)
                                have q1214 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨13248777566954510192209, 0, 27901562499⟩) (⟨1, 0, 0⟩) (⟨13248777566982411754709, 0, 27901562499⟩) rfl
                                have q1215 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨13248777566982411754709, 0, 27901562499⟩ RankCircuits.Cash.Proof.eps) q1203
                                have q1216 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1214 q1215
                                let q1217 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨13248777566982411754709, 0, 27901562499⟩ RankCircuits.Cash.Proof.eps) q1203
                                have q1218 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1216 (@RankCircuits.Cash.Proof.aj ℝ q4 q1217 q1209)
                                have q1219 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 12232925077357504, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q376
                                have q1220 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1217 q1209) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 12232925077357504, 17856⟩ (RankCircuits.Cash.Proof.pre
                                  (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q376)
                                have q1221 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1218 q1219 q1220
                                have q1222 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨13248777566954510192209, 0, 27901562499⟩) rfl
                                have q1223 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨13248777566954510192209, 0, 27901562499⟩) (⟨13248777566954510192209, 0, 27901562499⟩) q35 rfl
                                have q1224 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨13248777566954510192209, 0, 27901562499⟩) (⟨0, 12232925077357504, 17856⟩) q23 rfl
                                have q1225 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1223 q1224 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                have q1226 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q40 q1222 q1225
                                have q1228 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q288
                                let q1229 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q288) 1 RankCircuits.Cash.Proof.eps
                                have q1230 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1229 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q1231 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1229 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                let q1232 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1229
                                let q1233 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1229
                                have q1234 := @RankCircuits.Cash.Proof.left1 ℝ _ q358 q1232 q1233 RankCircuits.Cash.Proof.z q358 q1231 (@RankCircuits.Cash.Proof.azr ℝ q4 q358)
                                have q1235 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1228 q198 q286 q1230 q1234
                                have q1236 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1235)
                                have q1237 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q350) (@Eq.refl Bool true)
                                have q1238 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1229) (@Eq.refl Bool true)
                                have q1239 := @RankCircuits.Cash.Proof.mulL ℝ _ q358 q1232 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q360 q1233 (RankCircuits.Cash.Proof.node q360 q1233) q1237 q1238
                                  (@RankCircuits.Cash.Proof.aj ℝ q4 q360 q1233)
                                have q1240 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q291
                                have q1241 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1147 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q1242 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1147 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                let q1243 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q291) 1 RankCircuits.Cash.Proof.eps
                                let q1244 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1243
                                have q1245 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1242 (@RankCircuits.Cash.Proof.azl ℝ q4 q1244)
                                have q1246 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1143 q1240 q293 q1241 q1245
                                have q1247 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1243 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q1248 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1242 q1247 q18
                                have q1249 := RankCircuits.Cash.L.negD _ _ 4 q1248 (RankCircuits.Cash.L.packD _ _ q1246)
                                have q1250 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1147) rfl
                                have q1251 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1243) rfl
                                let q1252 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1243
                                have q1253 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1250 q1251 (@RankCircuits.Cash.Proof.aj ℝ q4 q1148 q1252)
                                have q1254 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q581 q1253 q1249
                                have q1255 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1148 q1252) RankCircuits.Cash.Proof.Kind.eq q1254
                                have q1256 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1147) rfl
                                have q1257 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1243) rfl
                                let q1258 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q1147
                                let q1259 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1243
                                have q1260 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1256 q1257 (@RankCircuits.Cash.Proof.aj ℝ q4 q1258 q1259)
                                let q1262 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q301) 1 RankCircuits.Cash.Proof.eps
                                let q1263 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1262
                                let q1264 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q304) 1 RankCircuits.Cash.Proof.eps
                                let q1265 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1263 q620) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1264)
                                have q1266 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q304
                                have q1267 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q301
                                let q1268 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1264
                                have q1269 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q770 (@RankCircuits.Cash.Proof.azr ℝ q4 q1263)
                                have q1270 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1264 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q1271 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1269 q1270 (@RankCircuits.Cash.Proof.azr ℝ q4 q1263)
                                have q1272 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1266 q622 q1267 q302 (@RankCircuits.Cash.Proof.ajs ℝ q4 q1268 q650) q1271
                                have q1273 := @RankCircuits.Cash.L.weaken ℝ _ q301 1 3 rfl (RankCircuits.Cash.L.refute _ _ q334)
                                have q1275 := fun (q1261 : RankCircuits.Cash.L.D q1265 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1272 q1273 q1261
                                have q1276 := @RankCircuits.Cash.L.unpackD ℝ q4 q1265 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1275)
                                have q1277 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1264) rfl
                                have q1278 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1262) (@Eq.refl Bool true)
                                have q1279 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q619) rfl
                                let q1280 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q1262
                                let q1281 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q619
                                have q1282 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1278 q1279 (@RankCircuits.Cash.Proof.aj ℝ q4 q1280 q1281)
                                let q1283 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q1264
                                have q1284 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1280 q1281) q1283
                                have q1285 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1282 q1277 q1284
                                let q1286 := RankCircuits.Cash.Proof.node q1259 q1280
                                have q1287 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1259 q1280) (@RankCircuits.Cash.Proof.aj ℝ q4 q1286 q1281)
                                let q1288 := RankCircuits.Cash.Proof.node q1286 q1281
                                have q1289 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1287 (@RankCircuits.Cash.Proof.aj ℝ q4 q1258 q1288)
                                have q1290 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1258 q1288) q1283
                                have q1291 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1289 q1290
                                have q1292 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1255 q1260) (RankCircuits.Cash.Proof.heqMul _ _ _ q1276 q1285) q1291
                                have q1293 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q310
                                have q1294 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1175 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q1295 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1175 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                let q1296 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q310) 1 RankCircuits.Cash.Proof.eps
                                let q1297 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1296
                                have q1298 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1295 (@RankCircuits.Cash.Proof.azl ℝ q4 q1297)
                                have q1299 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1178 q1293 q311 q1294 q1298
                                have q1300 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1296 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q1301 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1295 q1300 q18
                                have q1302 := RankCircuits.Cash.L.negD _ _ 4 q1301 (RankCircuits.Cash.L.packD _ _ q1299)
                                have q1303 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1175) rfl
                                have q1304 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1296) rfl
                                have q1305 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1303 q1304 (@RankCircuits.Cash.Proof.aj ℝ _ q1180 _)
                                have q1306 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q581 q1305 q1302
                                have q1307 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1180 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1296)) RankCircuits.Cash.Proof.Kind.eq q1306
                                have q1308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1175) rfl
                                have q1309 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨64, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1296) rfl
                                have q1310 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1308 q1309 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                let q1311 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q1175
                                let q1312 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q1296
                                let q1313 := RankCircuits.Cash.Proof.node q1286 q1312
                                have q1314 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1286 q1312) (@RankCircuits.Cash.Proof.aj ℝ q4 q1313 q1281)
                                let q1315 := RankCircuits.Cash.Proof.node q1258 q1311
                                let q1316 := RankCircuits.Cash.Proof.node q1313 q1281
                                have q1317 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1258 q1311) q1314 (@RankCircuits.Cash.Proof.aj ℝ q4 q1315 q1316)
                                have q1318 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1315 q1316) q1283
                                have q1319 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1317 q1318
                                have q1320 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1292 (RankCircuits.Cash.Proof.heqMul _ _ _ q1307 q1310) q1319
                                let q1321 := RankCircuits.Cash.Proof.node q360 q1313
                                have q1322 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q360 q1313) (@RankCircuits.Cash.Proof.aj ℝ q4 q1321 q1281)
                                let q1323 := RankCircuits.Cash.Proof.node q1321 q1281
                                have q1324 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1322 (@RankCircuits.Cash.Proof.aj ℝ q4 q1315 q1323)
                                have q1325 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1315 q1323) (RankCircuits.Cash.Proof.node q1283 q1233)
                                have q1326 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1324 (@RankCircuits.Cash.Proof.ajs ℝ q4 q1233 q1283) q1325
                                have q1327 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1236 q1239) q1320 q1326
                                have q1328 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1262 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q1329 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1262 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                let q1330 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1144
                                have q1331 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1329 (@RankCircuits.Cash.Proof.azl ℝ q4 q1330)
                                have q1332 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1267 q1142 q299 q1328 q1331
                                have q1333 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1144 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q1334 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1262) q1330 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1262) (RankCircuits.Cash.Proof.leaf
                                  ⟨0, 1, 0⟩ q1144) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1329 q1333 q18
                                have q1335 := RankCircuits.Cash.L.negD _ _ 4 q1334 (RankCircuits.Cash.L.packD _ _ q1332)
                                have q1336 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1262) rfl
                                have q1337 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1144) rfl
                                let q1338 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1144
                                have q1339 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1336 q1337 (@RankCircuits.Cash.Proof.aj ℝ q4 q1263 q1338)
                                have q1340 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q581 q1339 q1335
                                have q1341 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1263 q1338) RankCircuits.Cash.Proof.Kind.eq q1340
                                have q1342 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1262) rfl
                                have q1343 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨16, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1144) rfl
                                let q1344 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q1262
                                let q1345 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q1144
                                have q1346 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1342 q1343 (@RankCircuits.Cash.Proof.aj ℝ q4 q1344 q1345)
                                have q1347 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q375) rfl
                                have q1348 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q538) rfl
                                have q1349 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q619) rfl
                                let q1350 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q538
                                let q1351 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q619
                                have q1352 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1348 q1349 (@RankCircuits.Cash.Proof.aj ℝ q4 q1350 q1351)
                                have q1353 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1350 q1351) (RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q375)
                                have q1354 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1352 q1347 q1353
                                have q1355 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨254, 0, 0⟩) (⟨254, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q619) rfl
                                have q1356 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨254, 0, 0⟩) (⟨0, 127, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q375) rfl
                                have q1357 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1355 q1356 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                have q1358 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q375 (⟨128, 0, 0⟩) (⟨0, 127, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q1359 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q619 (⟨128, 0, 0⟩) (⟨254, 0, 0⟩) (⟨382, 0, 0⟩) rfl
                                let q1360 := RankCircuits.Cash.Proof.leaf ⟨382, 0, 0⟩ q619
                                have q1361 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1359 (@RankCircuits.Cash.Proof.aj ℝ q4 q1350 q1360)
                                have q1362 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1350 q1360) q640
                                have q1363 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1361 q1358 q1362
                                have q1364 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q627 q1354) (RankCircuits.Cash.Proof.heqMul _ _ _ q651 q1357) q1363
                                have q1365 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1341 q1346) q1364 (@RankCircuits.Cash.Proof.right0 ℝ _ _ q640 _ _ _
                                  (@RankCircuits.Cash.Proof.left1 ℝ _ q1344 q1345 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1345 _) (@RankCircuits.Cash.Proof.aj ℝ _ q1344 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q640))
                                have q1366 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1262 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                                have q1367 := @RankCircuits.Cash.Proof.left1 ℝ _ q1259 q1280 q1344 RankCircuits.Cash.Proof.z q1259 q1366 (@RankCircuits.Cash.Proof.azr ℝ q4 q1259)
                                let q1368 := RankCircuits.Cash.Proof.node q1259 q1312
                                have q1369 := @RankCircuits.Cash.Proof.left0 ℝ _ q1286 q1312 q1344 q1259 q1368 q1367 (@RankCircuits.Cash.Proof.aj ℝ q4 q1259 q1312)
                                have q1370 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1369 (@RankCircuits.Cash.Proof.aj ℝ q4 q360 q1368)
                                have q1371 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q619 (⟨16, 0, 0⟩) (⟨382, 0, 0⟩) (⟨398, 0, 0⟩) rfl
                                let q1372 := RankCircuits.Cash.Proof.leaf ⟨398, 0, 0⟩ q619
                                have q1373 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1371 (@RankCircuits.Cash.Proof.aj ℝ q4 q1350 q1372)
                                let q1374 := RankCircuits.Cash.Proof.node q1350 q1372
                                have q1375 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1373 (@RankCircuits.Cash.Proof.aj ℝ q4 q1345 q1374)
                                let q1376 := RankCircuits.Cash.Proof.node q360 q1368
                                let q1377 := RankCircuits.Cash.Proof.node q1345 q1374
                                have q1378 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1370 q1375 (@RankCircuits.Cash.Proof.aj ℝ q4 q1376 q1377)
                                let q1379 := RankCircuits.Cash.Proof.node q1376 q1377
                                have q1380 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1378 (@RankCircuits.Cash.Proof.aj ℝ q4 q1315 q1379)
                                let q1381 := RankCircuits.Cash.Proof.node q1233 q640
                                have q1382 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1233 q640) (@RankCircuits.Cash.Proof.aj ℝ q4 q1283 q1381)
                                have q1383 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1315 q1379) (RankCircuits.Cash.Proof.node q1283 q1381)
                                have q1384 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1380 q1382 q1383
                                have q1385 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1327 q1365 q1384
                                have q1386 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1147 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                have q1387 := @RankCircuits.Cash.Proof.left1 ℝ _ q458 q1154 q1258 RankCircuits.Cash.Proof.z q458 q1386 (@RankCircuits.Cash.Proof.azr ℝ q4 q458)
                                have q1388 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1175 (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) rfl
                                have q1389 := @RankCircuits.Cash.Proof.both ℝ _ q1157 q1196 q1258 q1311 q458 RankCircuits.Cash.Proof.z q458 q1387 q1388 (@RankCircuits.Cash.Proof.azr ℝ q4 q458)
                                have q1390 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨13248777566982411754709, 0, 27901562499⟩ RankCircuits.Cash.Proof.eps) q458
                                have q1391 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1389 q1390
                                have q1392 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1144 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                have q1393 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q538 (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) rfl
                                have q1394 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q619 (⟨64, 0, 0⟩) (⟨398, 0, 0⟩) (⟨462, 0, 0⟩) rfl
                                let q1395 := RankCircuits.Cash.Proof.leaf ⟨462, 0, 0⟩ q619
                                have q1396 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1393 q1394 (@RankCircuits.Cash.Proof.azl ℝ q4 q1395)
                                have q1397 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1392 q1396 (@RankCircuits.Cash.Proof.azl ℝ q4 q1395)
                                have q1398 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1397 (@RankCircuits.Cash.Proof.aj ℝ q4 q1376 q1395)
                                have q1399 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1391 q1398 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                have q1400 := @RankCircuits.Cash.Proof.right1 ℝ _ q1233 q640 q376 RankCircuits.Cash.Proof.z q1233 q679 (@RankCircuits.Cash.Proof.azr ℝ q4 q1233)
                                have q1401 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 12232925077357504, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1283
                                let q1402 := RankCircuits.Cash.Proof.node q1283 (RankCircuits.Cash.Proof.leaf ⟨0, 12232925077357504, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                have q1403 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1401 q1400 (@RankCircuits.Cash.Proof.aj ℝ q4 q1402 q1233)
                                have q1404 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                  ⟨13248777566982411754709, 0, 27901562499⟩ RankCircuits.Cash.Proof.eps) q458) (RankCircuits.Cash.Proof.node q1376 q1395)) (RankCircuits.Cash.Proof.node q1402 q1233)
                                have q1405 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1399 q1403 q1404
                                let q1408 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q307) 1 RankCircuits.Cash.Proof.eps
                                let q1409 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1297 q650) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1408)
                                have q1410 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q307
                                have q1411 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1296 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q1412 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1411 q770 q18
                                let q1413 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1408
                                have q1414 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1412 (@RankCircuits.Cash.Proof.azl ℝ q4 q1413)
                                have q1415 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1293 q622 q1410 q308 (@RankCircuits.Cash.Proof.aj ℝ q4 q1297 q650) q1414
                                have q1416 := @RankCircuits.Cash.L.weaken ℝ _ q307 1 3 rfl (RankCircuits.Cash.L.refute _ _ q330)
                                have q1418 := fun (q1407 : RankCircuits.Cash.L.D q1409 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1415 q1416 (@RankCircuits.Cash.L.negD ℝ _ q1409 _ 3 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q1413 _ _ _
                                  (@RankCircuits.Cash.Proof.both ℝ _ q1297 q650 _ q620 _ _ _ q1300 q783 q18) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q1408 _ _ (@Eq.refl Bool true)) q18) q1407)
                                have q1419 := @RankCircuits.Cash.L.unpackD ℝ q4 q1409 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1418)
                                have q1420 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1408) rfl
                                have q1421 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1296) rfl
                                have q1422 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q619) rfl
                                have q1423 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1421 q1422 (@RankCircuits.Cash.Proof.aj ℝ _ _ q632)
                                let q1424 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q1296
                                let q1425 := RankCircuits.Cash.Proof.node q1424 q632
                                let q1426 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q1408
                                have q1427 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1423 q1420 (@RankCircuits.Cash.Proof.aj ℝ q4 q1425 q1426)
                                have q1428 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨992, 0, 0⟩) rfl
                                have q1429 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨992, 0, 0⟩) (⟨992, 0, 0⟩) q133 rfl
                                have q1430 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 124388, 17856⟩) (⟨992, 0, 0⟩) (⟨0, 123392896, 17856⟩) q23 rfl
                                have q1431 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1429 q1430 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                have q1432 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q138 q1428 q1431
                                have q1433 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨992, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1426
                                let q1434 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨992, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1426
                                have q1435 := @RankCircuits.Cash.Proof.aj ℝ q4 q1434 (RankCircuits.Cash.Proof.leaf ⟨0, 123392896, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                have q1436 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1433 q1435
                                have q1437 := @RankCircuits.Cash.Proof.aj ℝ q4 q1425 (RankCircuits.Cash.Proof.node q1434 (RankCircuits.Cash.Proof.leaf ⟨0, 123392896, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                  (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                have q1438 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1436 q1437
                                have q1439 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q1432 (RankCircuits.Cash.Proof.heqMul _ _ _ q1419 q1427) q1438
                                let q1440 := RankCircuits.Cash.Proof.leaf ⟨0, 992, 0⟩ q52
                                let q1441 := RankCircuits.Cash.Proof.node q1434 q1440
                                have q1442 := @RankCircuits.Cash.Proof.aj ℝ q4 q1441 (RankCircuits.Cash.Proof.leaf ⟨0, 123392896, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                have q1443 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1434 q1440) q1442
                                let q1444 := RankCircuits.Cash.Proof.node q1441 (RankCircuits.Cash.Proof.leaf ⟨0, 123392896, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                let q1445 := RankCircuits.Cash.Proof.leaf ⟨496, 0, 0⟩ q689
                                have q1446 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1443 (@RankCircuits.Cash.Proof.aj ℝ q4 q1444 q1445)
                                have q1447 := @RankCircuits.Cash.Proof.aj ℝ q4 q1425 (RankCircuits.Cash.Proof.node q1444 q1445)
                                have q1448 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1446 q1447
                                have q1449 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 992, 0⟩) (⟨0, 992, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q52) rfl
                                have q1450 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 992, 0⟩) (⟨496, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q689) rfl
                                have q1451 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1449 q1450 (@RankCircuits.Cash.Proof.aj ℝ q4 q1440 q1445)
                                have q1452 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q1439 (RankCircuits.Cash.Proof.heqMul _ _ _ q700 q1451) q1448
                                have q1453 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1408 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q1454 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1408 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q1455 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1408) q1268 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1408) RankCircuits.Cash.Proof.z q1268 q1454
                                  (@RankCircuits.Cash.Proof.azl ℝ q4 q1268)
                                have q1456 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1410 q1266 q305 q1453 q1455
                                have q1457 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1264 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q1458 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1454 q1457 q18
                                have q1459 := RankCircuits.Cash.L.negD _ _ 4 q1458 (RankCircuits.Cash.L.packD _ _ q1456)
                                have q1460 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1408) rfl
                                have q1461 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1264) rfl
                                have q1462 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1460 q1461 (@RankCircuits.Cash.Proof.aj ℝ _ q1413 _)
                                have q1463 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q581 q1462 q1459
                                have q1464 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1413 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1264)) RankCircuits.Cash.Proof.Kind.eq q1463
                                have q1465 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1408) rfl
                                have q1466 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨32, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1264) rfl
                                have q1467 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1465 q1466 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                have q1468 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨992, 0, 0⟩) (⟨0, 2976, 0⟩) q23 rfl
                                have q1469 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨992, 0, 0⟩) (⟨0, 992, 0⟩) q133 rfl
                                have q1470 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨992, 0, 0⟩) (⟨992, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q52) rfl
                                have q1471 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1469 q1470 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                let q1472 := RankCircuits.Cash.Proof.leaf ⟨992, 0, 0⟩ q52
                                have q1473 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 992, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1472) (RankCircuits.Cash.Proof.leaf ⟨0, 2976, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                have q1474 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1471 q1468 q1473
                                have q1475 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q144 q1428 q1474
                                have q1476 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1464 q1467) q1475 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                  (@RankCircuits.Cash.Proof.right0 ℝ _ _ q1472 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1472)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                  (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                have q1477 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                  (⟨0, 2976, 0⟩) (⟨12232925253892832, 0, 17856⟩) (⟨12232925200750400, 0, 17856⟩) rfl
                                let q1478 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q1264
                                have q1479 := @RankCircuits.Cash.Proof.aj ℝ q4 q1478 (RankCircuits.Cash.Proof.leaf ⟨12232925200750400, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                have q1480 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1477 q1479
                                let q1481 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 992, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q1408)) q1472
                                let q1482 := RankCircuits.Cash.Proof.node q1478 (RankCircuits.Cash.Proof.leaf ⟨12232925200750400, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                have q1483 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1480 (@RankCircuits.Cash.Proof.aj ℝ q4 q1481 q1482)
                                let q1484 := RankCircuits.Cash.Proof.node q1481 q1482
                                have q1485 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 13248777567010313317209, 27901562499⟩ RankCircuits.Cash.Proof.eps) q1484
                                have q1486 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1483 q1485
                                have q1487 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨13248777567010313317209, 0, 27901562499⟩) rfl
                                have q1488 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨13248777567010313317209, 0, 27901562499⟩) (⟨0, 13248777567010313317209, 27901562499⟩) q35 rfl
                                have q1489 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨13248777567010313317209, 0, 27901562499⟩) (⟨12232925253892832, 0, 17856⟩) q23 rfl
                                have q1490 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1488 q1489 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                have q1491 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q738 q1487 q1490
                                have q1492 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q1476 q1491 q1486
                                have q1493 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q52 (⟨0, 992, 0⟩) (⟨992, 0, 0⟩) rfl
                                have q1494 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                  (⟨992, 0, 0⟩) (⟨0, 992, 0⟩) rfl
                                have q1495 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1408 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                have q1496 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1494 q1495 q18
                                have q1497 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1496 q1493 q18
                                have q1498 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                  (⟨0, 123392896, 17856⟩) (⟨12232925200750400, 0, 17856⟩) (⟨12232925077357504, 0, 17856⟩) rfl
                                have q1499 := @RankCircuits.Cash.Proof.aj ℝ q4 q1478 (RankCircuits.Cash.Proof.leaf ⟨12232925077357504, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                have q1500 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1498 q1499
                                let q1501 := RankCircuits.Cash.Proof.node q1478 (RankCircuits.Cash.Proof.leaf ⟨12232925077357504, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                have q1502 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1497 q1500 (@RankCircuits.Cash.Proof.azl ℝ q4 q1501)
                                let q1503 := RankCircuits.Cash.Proof.node q1501 q1445
                                have q1504 := @RankCircuits.Cash.Proof.left0 ℝ _ q1444 q1445 q1484 q1501 q1503 q1502 (@RankCircuits.Cash.Proof.aj ℝ q4 q1501 q1445)
                                have q1505 := @RankCircuits.Cash.Proof.ajs ℝ q4 q1425 (RankCircuits.Cash.Proof.leaf ⟨0, 13248777567010313317209, 27901562499⟩ RankCircuits.Cash.Proof.eps)
                                have q1506 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 13248777567010313317209, 27901562499⟩ RankCircuits.Cash.Proof.eps) q1425) q1503
                                have q1507 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1505 q1504 q1506
                                have q1508 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q1452 q1492 q1507
                                have q1509 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 496, 0⟩) (⟨0, 496, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q619) rfl
                                have q1510 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 496, 0⟩) (⟨496, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q764) rfl
                                have q1511 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 496, 0⟩) (⟨0, 496, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q689) rfl
                                have q1512 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1510 q1511 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                let q1513 := RankCircuits.Cash.Proof.leaf ⟨0, 496, 0⟩ q619
                                let q1514 := RankCircuits.Cash.Proof.leaf ⟨496, 0, 0⟩ q764
                                let q1515 := RankCircuits.Cash.Proof.leaf ⟨0, 496, 0⟩ q689
                                have q1516 := @RankCircuits.Cash.Proof.aj ℝ q4 q1513 (RankCircuits.Cash.Proof.node q1514 q1515)
                                have q1517 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1509 q1512 q1516
                                have q1518 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨496, 0, 0⟩) rfl
                                have q1519 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨496, 0, 0⟩) (⟨0, 496, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q764) rfl
                                have q1520 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q835 q1518 q1519
                                have q1521 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q764 (⟨496, 0, 0⟩) (⟨0, 496, 0⟩) rfl
                                have q1522 := @RankCircuits.Cash.Proof.left0 ℝ _ q1514 q1515 (RankCircuits.Cash.Proof.leaf ⟨0, 496, 0⟩ q764) RankCircuits.Cash.Proof.z q1515 q1521 (@RankCircuits.Cash.Proof.azl ℝ q4 q1515)
                                have q1523 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1522 (@RankCircuits.Cash.Proof.aj ℝ q4 q1513 q1515)
                                have q1524 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q789 q1517) q1520 q1523
                                let q1526 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1244 q650) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1229)
                                have q1527 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1243 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q1528 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1527 q770 q18
                                have q1529 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1229)
                                have q1530 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1528 q1529
                                have q1531 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1240 q622 q1228 q289 (@RankCircuits.Cash.Proof.aj ℝ q4 q1244 q650) q1530
                                have q1532 := @RankCircuits.Cash.L.weaken ℝ _ q288 1 3 rfl (RankCircuits.Cash.L.refute _ _ q342)
                                have q1534 := fun (q1525 : RankCircuits.Cash.L.D q1526 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1531 q1532 (@RankCircuits.Cash.L.negD ℝ _ q1526 _ 3 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                  (@RankCircuits.Cash.Proof.both ℝ _ q1244 q650 _ q620 _ _ _ q1247 q783 q18) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q1229 _ _ (@Eq.refl Bool true)) q18) q1525)
                                have q1535 := @RankCircuits.Cash.L.unpackD ℝ q4 q1526 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1534)
                                have q1536 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1229) rfl
                                have q1537 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1243) rfl
                                have q1538 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1537 q998 (@RankCircuits.Cash.Proof.aj ℝ _ _ q1001)
                                let q1539 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1243
                                have q1540 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1539 q1001) q1232
                                have q1541 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1538 q1536 q1540
                                have q1542 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q619 (⟨0, 496, 0⟩) (⟨2, 0, 0⟩) (⟨0, 494, 0⟩) rfl
                                let q1543 := RankCircuits.Cash.Proof.leaf ⟨0, 494, 0⟩ q619
                                have q1544 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1542 (@RankCircuits.Cash.Proof.aj ℝ q4 q1539 q1543)
                                let q1545 := RankCircuits.Cash.Proof.node q1515 q1232
                                have q1546 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1539 q1543) q1545
                                have q1547 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1544 (@RankCircuits.Cash.Proof.aj ℝ q4 q1515 q1232) q1546
                                have q1548 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q1524 (RankCircuits.Cash.Proof.heqMul _ _ _ q1535 q1541) q1547
                                have q1549 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q619 (⟨32, 0, 0⟩) (⟨0, 494, 0⟩) (⟨0, 462, 0⟩) rfl
                                let q1550 := RankCircuits.Cash.Proof.node q1539 q1424
                                let q1551 := RankCircuits.Cash.Proof.leaf ⟨0, 462, 0⟩ q619
                                have q1552 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1424 q1539) q1549 (@RankCircuits.Cash.Proof.aj ℝ q4 q1550 q1551)
                                let q1553 := RankCircuits.Cash.Proof.node q1550 q1551
                                have q1554 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 13248777567010313317209, 27901562499⟩ RankCircuits.Cash.Proof.eps) q1553
                                have q1555 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1552 q1554
                                have q1556 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q689 (⟨496, 0, 0⟩) (⟨0, 496, 0⟩) rfl
                                have q1557 := @RankCircuits.Cash.Proof.right0 ℝ _ q1515 q1232 q1445 RankCircuits.Cash.Proof.z q1232 q1556 (@RankCircuits.Cash.Proof.azl ℝ q4 q1232)
                                let q1558 := RankCircuits.Cash.Proof.node q1501 q1232
                                have q1559 := @RankCircuits.Cash.Proof.left1 ℝ _ q1501 q1445 q1545 q1232 q1558 q1557 (@RankCircuits.Cash.Proof.aj ℝ q4 q1501 q1232)
                                have q1560 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 13248777567010313317209, 27901562499⟩ RankCircuits.Cash.Proof.eps) q1553) q1558
                                have q1561 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1555 q1559 q1560
                                have q1562 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q1508 q1548 q1561
                                have q1563 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1243 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q1564 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1296 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                have q1565 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1563 q1564 q18
                                have q1566 := @RankCircuits.Cash.Proof.left1 ℝ _ q360 q1368 q1550 RankCircuits.Cash.Proof.z q360 q1565 (@RankCircuits.Cash.Proof.azr ℝ q4 q360)
                                have q1567 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q619 (⟨462, 0, 0⟩) (⟨0, 462, 0⟩) rfl
                                have q1568 := @RankCircuits.Cash.Proof.both ℝ _ q1376 q1395 q1550 q1551 q360 RankCircuits.Cash.Proof.z q360 q1566 q1567 (@RankCircuits.Cash.Proof.azr ℝ q4 q360)
                                have q1569 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨13248777566982411754709, 0, 27901562499⟩) (⟨0, 13248777567010313317209, 27901562499⟩) (⟨0, 1, 0⟩) rfl
                                have q1570 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1569 q1118
                                have q1571 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1570 q1568 (@RankCircuits.Cash.Proof.aj ℝ q4 q1119 q360)
                                have q1572 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1229 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                have q1573 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1264 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                have q1574 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                  (⟨0, 12232925077357504, 17856⟩) (⟨12232925077357504, 0, 17856⟩) rfl
                                have q1575 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1573 q1574 q18
                                have q1576 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1575 q1572 q18
                                have q1577 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.node q1119 q360)
                                have q1578 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1571 q1576 q1577
                                have q1582 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨144, 0, 0⟩) rfl
                                have q1583 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨144, 0, 0⟩) (⟨48, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q203) rfl
                                have q1584 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨144, 0, 0⟩) (⟨144, 0, 0⟩) q918 rfl
                                have q1585 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 143⟩) (⟨144, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q223) rfl
                                have q1586 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 35⟩) (⟨144, 0, 0⟩) (⟨4, 0, 0⟩) q925 rfl
                                have q1587 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1586 q1585 (@RankCircuits.Cash.Proof.aj ℝ q4 q214 q224)
                                have q1588 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1584 q1587 (@RankCircuits.Cash.Proof.aj ℝ q4 q208 q227)
                                have q1589 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1588 q1583 q241
                                have q1590 := RankCircuits.Cash.L.posScaleD _ _ _ _ q1582 q1589 (@RankCircuits.Cash.L.topD ℝ _ _)
                                have q1591 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q250 q197) (@RankCircuits.Cash.Proof.aj ℝ q4 q252 q253)
                                have q1592 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q150 (@RankCircuits.Cash.Proof.azl ℝ q4 q458)
                                have q1593 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q457 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q1594 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q1129 (RankCircuits.Cash.Proof.leaf
                                  ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q458 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q98 q1593 q18
                                have q1595 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q1129) q353 q1119 RankCircuits.Cash.Proof.z q353 q1594
                                  (@RankCircuits.Cash.Proof.azl ℝ q4 q353)
                                have q1596 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q1129) q358 q1119 RankCircuits.Cash.Proof.z q358 q1594
                                  (@RankCircuits.Cash.Proof.azl ℝ q4 q358)
                                have q1597 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q196 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q1598 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1597 (@RankCircuits.Cash.Proof.azr ℝ q4 q250)
                                have q1599 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1598 (@RankCircuits.Cash.Proof.aj ℝ q4 q252 q250)
                                have q1602 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨36, 0, 0⟩) rfl
                                have q1603 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨36, 0, 0⟩) (⟨0, 36, 0⟩) q35 rfl
                                have q1604 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 35⟩) (⟨36, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q168) rfl
                                have q1605 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1603 q1604 q170
                                have q1606 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q168 (⟨0, 1, 35⟩) (⟨1, 0, 35⟩) rfl
                                have q1607 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q98 q1606 q18
                                have q1608 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 35⟩ q168))
                                have q1609 := RankCircuits.Cash.L.posScaleD _ _ _ 7 q1602 q1605 (RankCircuits.Cash.L.negD _ _ _ q1607 q1608)
                                have q1613 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                  (⟨1, 0, 0⟩) (⟨918740792999616857, 0, 2232124999⟩) (⟨918740795231741857, 0, 2232124999⟩) rfl
                                have q1614 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 31841129490932408275500663, 111606249999999999⟩) (⟨0, 31841129379326158275500663, 111606249999999999⟩) rfl
                                have q1615 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 31841129379326158275500663, 111606249999999999⟩ RankCircuits.Cash.Proof.eps) q146
                                have q1616 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1614 q1615
                                let q1617 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 31841129379326158275500663, 111606249999999999⟩ RankCircuits.Cash.Proof.eps) q146
                                have q1618 := @RankCircuits.Cash.Proof.aj ℝ q4 q1617 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                have q1619 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1616 q1618
                                let q1620 := RankCircuits.Cash.Proof.node q1617 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                have q1621 := @RankCircuits.Cash.Proof.aj ℝ q4 q1620 (RankCircuits.Cash.Proof.leaf ⟨918740795231741857, 0, 2232124999⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                have q1622 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1619 q1613 q1621
                                have q1623 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨31841129490932408275500663, 0, 111606249999999999⟩) rfl
                                have q1624 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨31841129490932408275500663, 0, 111606249999999999⟩) (⟨0, 31841129490932408275500663, 111606249999999999⟩) q35 rfl
                                have q1625 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨31841129490932408275500663, 0, 111606249999999999⟩) (⟨918740792999616857, 0, 2232124999⟩) q23 rfl
                                have q1626 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1624 q1625 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                have q1627 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q738 q1623 q1626
                                have q1629 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                  (⟨0, 3, 0⟩) (⟨918740795231741857, 0, 2232124999⟩) (⟨918740788535366857, 0, 2232124999⟩) rfl
                                have q1630 := @RankCircuits.Cash.Proof.aj ℝ q4 q143 (RankCircuits.Cash.Proof.leaf ⟨918740788535366857, 0, 2232124999⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                have q1631 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1629 q1630
                                have q1632 := @RankCircuits.Cash.Proof.aj ℝ q4 q1620 (RankCircuits.Cash.Proof.node q143 (RankCircuits.Cash.Proof.leaf ⟨918740788535366857, 0, 2232124999⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                  (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                have q1633 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1631 q1632
                                have q1635 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                  (⟨0, 124388, 17856⟩) (⟨918740788535366857, 0, 2232124999⟩) (⟨918740772986866857, 0, 2232124999⟩) rfl
                                have q1636 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ q115 _ _ q115 q107 (@RankCircuits.Cash.Proof.azl ℝ q4 q115)) q1635 (@RankCircuits.Cash.Proof.aj ℝ _ q115 _)
                                have q1637 := @RankCircuits.Cash.Proof.aj ℝ q4 q1620 (RankCircuits.Cash.Proof.node q115 (RankCircuits.Cash.Proof.leaf ⟨918740772986866857, 0, 2232124999⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                  (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                have q1638 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1636 q1637
                                have q1640 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨31841129379326158275500663, 0, 111606249999999999⟩) (⟨0, 31841129379326158275500663, 111606249999999999⟩) rfl
                                have q1641 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1640 q957 q18
                                have q1642 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1641 q154
                                have q1643 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                  (⟨0, 459370388262356777, 1116062499⟩) (⟨918740772986866857, 0, 2232124999⟩) (⟨0, 198121, 124999⟩) rfl
                                have q1644 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q108 q1643 (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                have q1645 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 198121, 124999⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                have q1646 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1642 q1644 q1645
                                have q1649 := fun (q1 : ¬q3 ≤ e.s ^ 2) => have q448 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q447 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                  have q449 := (RankCircuits.Cash.L.posScaleD _ _ _ 1 q395 q408 (RankCircuits.Cash.L.packD _ _ q448) :); have q450 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q244 q394 q449 :); have q452 := (fun
                                  (q368 : RankCircuits.Cash.L.D q377 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q378 q379 q383 (@RankCircuits.Cash.Proof.left1 ℝ _ q374 q376 _ _ q374 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q375 _ _
                                  (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q374)) _ _ _ _ q388 (RankCircuits.Cash.L.refute _ _ q273) q450 q368 rfl :);
                                  have q453 := (@RankCircuits.Cash.L.unpackD ℝ q4 q377 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q452) :); have q534 := (fun (q532 : RankCircuits.Cash.L.D
                                  (RankCircuits.Cash.Proof.node q386 q259) 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q378 q379 q383 (@RankCircuits.Cash.Proof.left1 ℝ _ q374 q376 _ _ q374
                                  (@RankCircuits.Cash.Proof.cLeaf ℝ _ q375 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q374)) _ _ _ _ (@RankCircuits.Cash.L.posScaleD ℝ _ _ q372 _ 6 q244 q387 q532)
                                  (RankCircuits.Cash.L.refute _ _ q273) q450 (@RankCircuits.Cash.L.topD ℝ q4 q377) rfl :); have q535 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q244 q387 (RankCircuits.Cash.L.refute _ _ q534) :);
                                  have q551 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q453 (RankCircuits.Cash.Proof.heqMul _ _ _ q545 q550) (@RankCircuits.Cash.Proof.left0 ℝ _ q374 q376 _ _ _
                                  (@RankCircuits.Cash.Proof.right0 ℝ _ q548 q549 q374 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q374 q548) (@RankCircuits.Cash.Proof.aj ℝ _ _ q549)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q376)) :);
                                  have q566 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q551 (RankCircuits.Cash.Proof.heqMul _ _ _ q560 q565) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q376 _ _ _
                                  (@RankCircuits.Cash.Proof.both ℝ _ _ q549 q563 q564 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q563) (@RankCircuits.Cash.Proof.ajs ℝ _ q549 q564) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                  (@RankCircuits.Cash.Proof.aj ℝ _ _ q376)) :); have q580 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q571 q566 q579 :);
                                  have q685 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q580 q665 q684 :);
                                  have q910 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q685 q897 q909 :);
                                  have q911 := (RankCircuits.Cash.L.packD _ RankCircuits.Cash.Proof.Kind.gt q910 :); have q941 := (fun (q454 : RankCircuits.Cash.L.D q460 6) =>
                                  RankCircuits.Cash.L.Triangle.conflict _ _ _ _ _ _ _ _ _ _ _ q461 q378 q462 q463 q464 q467 q935 q938 q531 _ _ _ _ 2 _ q535 q939 (@RankCircuits.Cash.L.topD ℝ q4 q370) q454
                                  (RankCircuits.Cash.L.negD _ _ 1 q916 q911) q933 (@Eq.refl Bool true) :); have q942 := (@RankCircuits.Cash.L.unpackD ℝ q4 q460 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q941) :);
                                  have q943 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q453 q942 (@RankCircuits.Cash.Proof.left0 ℝ _ q374 q376 q460 _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ q459 q374 q458 _
                                  (@RankCircuits.Cash.Proof.right0 ℝ _ q455 q458 q374 _ q458 q912 (@RankCircuits.Cash.Proof.azl ℝ q4 q458)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q458)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q376)) :);
                                  have q964 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q943 q963 (@RankCircuits.Cash.Proof.both ℝ _ _ q376 q51 q947 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ q458 q51 _ _
                                  (@RankCircuits.Cash.Proof.aj ℝ _ q458 q51) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.right1 ℝ _ q359 q946 q376 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q376 q946)
                                  (@RankCircuits.Cash.Proof.aj ℝ _ q359 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                  have q981 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q969 q964 q980 :);
                                  have q1019 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q981 q1008 q1018 :); have q1141 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q453
                                  (RankCircuits.Cash.Proof.heqMul _ _ _ q545 q1136) q1140 :); have q1164 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q942 (RankCircuits.Cash.Proof.heqMul _ _ _ q1151 q1156) q1163 :);
                                  have q1173 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q1141 q1164 q1172 :);
                                  have q1213 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q1173 (RankCircuits.Cash.Proof.heqMul _ _ _ q1191 q1200) q1212 :);
                                  have q1227 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q1226 q1213 q1221 :);
                                  have q1406 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q1227 q1385 q1405 :);
                                  have q1579 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q1406 q1562 q1578 :);
                                  have q1580 := (RankCircuits.Cash.L.packD _ RankCircuits.Cash.Proof.Kind.gt q1579 :); have q1581 := (RankCircuits.Cash.L.negD _ _ 1
                                  (@RankCircuits.Cash.Proof.both ℝ _ q1119 q360 _ q358 _ _ _ q1130 q351 q18) q1580 :); have q1601 := (fun (q194 : RankCircuits.Cash.L.D q195 1) =>
                                  have q1043 := (@RankCircuits.Cash.L.unpackD ℝ q4 q195 RankCircuits.Cash.Proof.Kind.gt q194 :); have q1056 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q1043 q1048 q1055 :);
                                  have q1067 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q1042 q1056 q1066 :);
                                  have q1078 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q1035 q1067 q1077 :);
                                  have q1112 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q1078 q1104 q1111 :);
                                  have q1126 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q1019 q1112 q1125 :);
                                  have q1127 := (RankCircuits.Cash.L.packD _ RankCircuits.Cash.Proof.Kind.gt q1126 :);
                                  (RankCircuits.Cash.L.Triangle.conflict _ _ _ _ _ _ _ _ _ _ _ q1591 q462 q347 q198 q1592 q1595 q1596 q1599 q243 _ _ _ 2 2 _ q365 q367 (@RankCircuits.Cash.L.topD ℝ q4 q197)
                                  (RankCircuits.Cash.L.negD _ _ 1 q1131 q1127) q1581 q1590 (@Eq.refl Bool true) :) :); have q1611 := (fun (q145 : RankCircuits.Cash.L.D q148 6) =>
                                  RankCircuits.Cash.L.Triangle.conflict _ _ _ _ _ _ _ _ _ _ _ q149 q55 q56 (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q7 q6 q9 q8 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q35
                                  (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) q151 (@RankCircuits.Cash.Proof.left0 ℝ _ q147 q115 _ _ q115 (@RankCircuits.Cash.Proof.both ℝ _ _ q146 _ q51 _ _ _ q98
                                  (@RankCircuits.Cash.Proof.cLeaf ℝ _ q50 _ _ (@Eq.refl Bool true)) q18) (@RankCircuits.Cash.Proof.azl ℝ q4 q115)) q157 q159 q173 _ _ _ _ _ _ q191 (@RankCircuits.Cash.L.topD ℝ q4 q48) q193
                                  (RankCircuits.Cash.L.refute _ _ q1601) q145 q1609 rfl :); have q1612 := (@RankCircuits.Cash.L.unpackD ℝ q4 q148 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q1611) :);
                                  have q1628 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q1612 q1627 q1622 :);
                                  have q1634 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q144 q1628 q1633 :);
                                  have q1639 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q138 q1634 q1638 :);
                                  have q1647 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q124 q1639 q1646 :);
                                  have q1648 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q30 q1647 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q187 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _
                                  (@Eq.refl Bool true)) q18) :); (RankCircuits.Cash.Proof.hfalse q1648 :)
                                exact Classical.byContradiction q1649))

end Panel
namespace Pack

variable (M : Pack e S) {U : Type} [Finite U] (h : U → ℝ)

abbrev Key := (k : M.K) × (M.A k).T

abbrev Ix := (b : M.Key) × ((M.A b.1).I × (M.A b.1).Pairs b.2)

def X (i : M.Ix) := (M.A i.1.1).X i.2.1 i.2.2.val

theorem claim_eq :
    ∑ᶠ i : M.Ix, Nat.card U * (M.A i.1.1).value =
      ∑ᶠ b : M.Key, ((M.cert h).B b).claim := by
  rw [FS.sigma]
  apply finsum_congr
  intro b
  rw [FS.prod]
  dsimp
  simp only [FS.const,cert,Block.claim,block,Panel.value,Nat.card_prod,Nat.cast_mul]
  ring

variable (v : e.Valid) (hf : Fits e S)
include v hf

/-- Total block claims nearly cover the repeated input mass on `M.out.xs`,
measured nominally. -/
theorem load :
    Up (e.s^2) (Nat.card U * (e.factor * S.weight M.out.xs))
      (∑ᶠ b : M.Key, ((M.cert h).B b).claim) := by
  rw [←M.claim_eq h]
  have hc : S.weight M.out.xs ≤ ∑ᶠ i, S.weight (M.X i) := by
    apply hf.weight_cover v
    intro x hx
    obtain ⟨k,hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨i,j,hx⟩ := (M.valid k).full x hx
    exact ⟨⟨⟨k,(M.A k).tile j⟩,i,j,rfl⟩,hx⟩
  rw [←mul_finsum]
  apply Up.mul_left _ (by positivity)
  refine Up.of_left ?_ (mul_nonneg v.factor_pos.le (hf.weight_nonneg v _))
    (mul_le_mul_of_nonneg_left hc v.factor_pos.le)
  rw [mul_finsum]
  exact Up.fsum fun i => (M.valid i.1.1).load v i.2.1 i.2.2.val

theorem mass (hh : ∀ d, |h d| ≤ 1) :
    Up (e.s^498) (activationMass e S h)
      (Nat.card U * (e.factor * S.weight Set.univ)) := by
  unfold activationMass
  rw [FS.prod, FS.comm, ←FS.const]
  apply Up.fsum
  intro d
  rw [Stock.weight_univ, mul_finsum]
  exact Up.fsum fun x => ((hf.good v (hh d) x).mass_close v).up

set_option maxHeartbeats 4000000 in
theorem claim (hh : ∀ d, |h d| ≤ 1) {tol : ℝ}
    (ht : e.s ≤ tol)
    (hw : Up (tol/2) (S.weight Set.univ) (S.weight M.out.xs)) :
    (1 - tol) * Real.log 2 * activationMass e S h ≤ (M.cert h).claim := by
  have hl := ((mass h v hf hh).trans ((hw.mul_left v.factor_pos.le).mul_left
    (Nat.cast_nonneg (α:=ℝ) (Nat.card U)))).trans (M.load h v hf)
  have hl := hl.widen (b:=3*tol/4) (by
    have : e.s^498 + e.s^2 ≤ tol/4 := by (set_option backward.isDefEq.respectTransparency false in
                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                          let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                          let q5 := RankCircuits.Cash.Proof.pre e.s 1 RankCircuits.Cash.Proof.eps
                                          let q6 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                                          let q7 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q6) 1 RankCircuits.Cash.Proof.eps
                                          let q8 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                          let q9 := RankCircuits.Cash.Proof.pre tol 1 RankCircuits.Cash.Proof.eps
                                          let q10 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                          let q11 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q10) 1 RankCircuits.Cash.Proof.eps
                                          let q12 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                                          let q13 := RankCircuits.Cash.Proof.node q8 q12
                                          have q14 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q6
                                          have q15 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q10
                                          have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q17 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q16 (@RankCircuits.Cash.Proof.azr ℝ q4 q6)
                                          have q18 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                          have q19 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q18
                                          have q20 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 e.s) q19 (@RankCircuits.Cash.Proof.azr ℝ q4 q6)
                                          have q21 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q20 (And.left (And.right (Env.Valid.scales v)))
                                          have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q24 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q22 q23 q18
                                          have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q26 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 e.s) q25
                                          have q27 := @RankCircuits.Cash.Proof.ajs ℝ q4 q10 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                          have q28 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 tol) q26 q27
                                          have q29 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q28 ht
                                          have q30 := RankCircuits.Cash.L.negD _ _ 5 q24 (RankCircuits.Cash.L.packD _ _ q29)
                                          have q32 := fun (q3 : RankCircuits.Cash.L.D q13 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q14 q15 q17 (@RankCircuits.Cash.Proof.left1 ℝ _ q8 q12 _ _ q8
                                            (@RankCircuits.Cash.Proof.cLeaf ℝ _ q11 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q8)) 1 _ 6 _ (RankCircuits.Cash.L.packD _ _ q21) (@RankCircuits.Cash.L.topD ℝ q4 q10) q30 q3 rfl
                                          have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q34 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q35 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q33 q34 q18
                                          have q36 := RankCircuits.Cash.L.negD _ _ _ q35 (RankCircuits.Cash.L.refute _ _ q32)
                                          let q37 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                                          let q38 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                          have q39 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q37 q38) RankCircuits.Cash.Proof.Kind.ge q36
                                          have q40 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                                          have q41 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                          have q42 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q43 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                                          have q44 := RankCircuits.Cash.L.log2Upper _ _ q41 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q42 q43)
                                          have q45 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                          have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q45 rfl
                                          have q47 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                          have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q47 rfl
                                          have q49 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q46 q48 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q50 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q40 q49 (RankCircuits.Cash.L.packD _ _ q44)
                                          have q51 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                            ⟨0, 100000000, 69314718⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q50
                                          have q52 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨176831811834700903171, 0, 223212499999⟩) rfl
                                          have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨176831811834700903171, 0, 223212499999⟩) (⟨176831811834700903171, 0, 223212499999⟩) q45 rfl
                                          have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨176831811834700903171, 0, 223212499999⟩) (⟨0, 20409149962472, 17856⟩) q47 rfl
                                          have q55 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q53 q54 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q56 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q51 q52 q55
                                          let q57 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 2 RankCircuits.Cash.Proof.eps)
                                          have q58 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q57
                                          have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 1 1 q45) rfl
                                          have q60 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q7 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q61 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          let q62 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q57) 1 RankCircuits.Cash.Proof.eps
                                          let q63 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q62
                                          have q64 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q61 (@RankCircuits.Cash.Proof.azr ℝ q4 q63)
                                          have q65 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q14 q58 q59 q60 q64
                                          have q66 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q65)
                                          have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q62) (@Eq.refl Bool true)
                                          have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q7) rfl
                                          let q69 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q62
                                          let q70 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q7
                                          have q71 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q67 q68 (@RankCircuits.Cash.Proof.aj ℝ q4 q69 q70)
                                          have q72 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q56 (RankCircuits.Cash.Proof.heqMul _ _ _ q66 q71) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q69 q70 _ _ _
                                            (@RankCircuits.Cash.Proof.aj ℝ _ _ q69) (@RankCircuits.Cash.Proof.aj ℝ _ _ q70) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                          have q73 := RankCircuits.Cash.Proof.preB (Nat.cast e.d) _ _ _ 1 1 q45
                                          have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q73 rfl
                                          let q75 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast e.d) 1 RankCircuits.Cash.Proof.eps
                                          let q76 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q75
                                          have q77 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q76
                                          let q78 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast e.d) 2 RankCircuits.Cash.Proof.eps
                                          let q79 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q78
                                          have q80 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q79
                                          let q81 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q76) 1 RankCircuits.Cash.Proof.eps
                                          have q82 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q81 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q83 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q81 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          let q84 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q79) 1 RankCircuits.Cash.Proof.eps
                                          let q85 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q84
                                          have q86 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q83 (@RankCircuits.Cash.Proof.azr ℝ q4 q85)
                                          have q87 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q77 q80 q74 q82 q86
                                          have q88 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q87)
                                          have q89 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                                          have q90 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                          have q91 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                          have q92 := RankCircuits.Cash.L.log2Lower _ _ q41 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q90 q91)
                                          have q93 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q94 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q90 q93 q18
                                          have q95 := RankCircuits.Cash.L.negD _ _ 1 q94 (RankCircuits.Cash.L.packD _ _ q92)
                                          have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q45 rfl
                                          have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q47 rfl
                                          have q98 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q96 q97 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q99 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q89 q98 q95
                                          have q100 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q101 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                          have q102 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q100 q101 q18
                                          have q103 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                            ⟨50000000, 0, 34657358⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q102 q99)
                                          have q104 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨176831812057913403171, 0, 223212499999⟩) rfl
                                          have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨176831812057913403171, 0, 223212499999⟩) (⟨0, 176831812057913403171, 223212499999⟩) q45 rfl
                                          have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨176831812057913403171, 0, 223212499999⟩) (⟨20409150282676, 0, 17856⟩) q47 rfl
                                          have q107 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q105 q106 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q108 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q103 q104 q107
                                          have q109 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q88 q108 (@RankCircuits.Cash.Proof.left0 ℝ _ q85 _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q85 _ _
                                            (@RankCircuits.Cash.Proof.aj ℝ _ q85 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                          let q111 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 498 RankCircuits.Cash.Proof.eps)
                                          let q112 := RankCircuits.Cash.Proof.node q111 q57
                                          let q113 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q112) 1 RankCircuits.Cash.Proof.eps
                                          let q114 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q113
                                          let q115 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 3⟩ q9)) 1 RankCircuits.Cash.Proof.eps
                                          let q116 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q115
                                          let q117 := RankCircuits.Cash.Proof.node q114 q116
                                          have q118 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q112
                                          have q119 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 3⟩ q9)
                                          have q120 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q9 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
                                          have q121 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q120 (@RankCircuits.Cash.Proof.azr ℝ q4 q112)
                                          have q122 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 3⟩) rfl
                                          have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q9) rfl
                                          have q125 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q34 (@RankCircuits.Cash.Proof.azr ℝ q4 q8)
                                          have q127 := fun (q124 : RankCircuits.Cash.L.D q10 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q14 q15 q17 q125 1 _ 6 _ (RankCircuits.Cash.L.packD _ _ q21) q124 q30
                                            (@RankCircuits.Cash.L.topD ℝ q4 q13) rfl
                                          have q128 := RankCircuits.Cash.L.posScaleD _ _ _ _ q122 q123 (RankCircuits.Cash.L.refute _ _ q127)
                                          have q129 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 e.s)
                                          have q130 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q129 q59
                                          have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 2 1 q45) rfl
                                          have q132 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q130 (@RankCircuits.Cash.Proof.normAtom ℝ q4 e.s) q131
                                          have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 3 3 q45) rfl
                                          have q134 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q132 q133
                                          have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 6 1 q45) rfl
                                          have q136 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q134 (@RankCircuits.Cash.Proof.normAtom ℝ q4 e.s) q135
                                          have q137 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 7 7 q45) rfl
                                          have q138 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q136 q137
                                          have q139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 14 1 q45) rfl
                                          have q140 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q138 (@RankCircuits.Cash.Proof.normAtom ℝ q4 e.s) q139
                                          have q141 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 15 15 q45) rfl
                                          have q142 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q140 q141
                                          have q143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 30 1 q45) rfl
                                          have q144 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q142 (@RankCircuits.Cash.Proof.normAtom ℝ q4 e.s) q143
                                          have q145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 31 31 q45) rfl
                                          have q146 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q144 q145
                                          have q147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 62 62 q45) rfl
                                          have q148 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q146 q147
                                          have q149 := RankCircuits.Cash.Proof.preB e.s _ _ _ 124 124 q45
                                          have q150 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q149 rfl
                                          have q151 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q148 q150
                                          have q152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 248 1 q45) rfl
                                          have q153 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q151 (@RankCircuits.Cash.Proof.normAtom ℝ q4 e.s) q152
                                          have q154 := RankCircuits.Cash.Proof.preB e.s _ _ _ 249 249 q45
                                          have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q154 rfl
                                          have q156 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q153 q155
                                          have q157 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q156 q130 (@RankCircuits.Cash.Proof.aj ℝ q4 q111 q57)
                                          have q158 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) q45 rfl
                                          have q159 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 4) q158
                                          have q160 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 tol) q159 q123
                                          have q161 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 tol 4) q160
                                          have q162 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q9 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
                                          have q163 := @RankCircuits.Cash.Proof.aj ℝ q4 q112 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 3⟩ q9)
                                          have q164 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q157 (RankCircuits.Cash.Proof.normNeg _ _ _ q161 q162) q163
                                          have q166 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q115 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          let q167 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q115
                                          have q168 := @RankCircuits.Cash.Proof.left1 ℝ _ q114 q116 q167 RankCircuits.Cash.Proof.z q114 q166 (@RankCircuits.Cash.Proof.azr ℝ q4 q114)
                                          let q174 := RankCircuits.Cash.Proof.pre e.s 1 q78
                                          let q175 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q174
                                          let q176 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q175) 1 RankCircuits.Cash.Proof.eps
                                          let q177 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q176
                                          have q178 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q175
                                          have q179 := @RankCircuits.Cash.L.linkOne ℝ q4 RankCircuits.Cash.L.Rules.realLaw
                                          have q180 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q181 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q180 (@RankCircuits.Cash.Proof.azl ℝ q4 q175)
                                          have q183 := RankCircuits.Cash.Proof.preR e.s _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q78)
                                          have q184 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q183 rfl
                                          have q187 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                          have q188 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨8, 0, 0⟩) rfl
                                          have q189 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨125, 0, 0⟩) rfl
                                          have q190 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨125, 0, 0⟩) (⟨1000, 0, 0⟩) q45 rfl
                                          have q191 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl
                                          have q192 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl
                                          have q193 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q45 rfl
                                          have q194 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                          have q195 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q45 rfl
                                          have q196 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q197 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q41 q41 q192 q192 q195 q196
                                          have q198 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q197 q41 q191 q192 q193 q194
                                          have q199 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                          have q200 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q198 q187 q188 q189 q190 q199
                                          have q201 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1000, 0⟩) (⟨1000, 0, 0⟩) rfl
                                          have q202 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps) q76 (RankCircuits.Cash.Proof.leaf
                                            ⟨1000, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q76 q201 (@RankCircuits.Cash.Proof.azl ℝ q4 q76)
                                          have q203 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1000, 0, 0⟩) rfl
                                          have q204 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) q45 rfl
                                          have q205 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl
                                          have q206 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q203 q204 (RankCircuits.Cash.L.packD _ _ q205)
                                          have q207 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999⟩) rfl
                                          have q208 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast e.d)
                                          have q209 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
                                          have q210 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 1000) q209
                                          have q211 := @RankCircuits.Cash.Proof.ajs ℝ q4 q76 (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps)
                                          have q212 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q208 q210 q211
                                          have q213 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q212 (And.left (Env.Valid.scales v))
                                          have q214 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q215 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q201 q214 q18
                                          have q216 := RankCircuits.Cash.L.negD _ _ 5 q215 (RankCircuits.Cash.L.packD _ _ q213)
                                          have q217 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) q45 rfl
                                          have q218 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q75) rfl
                                          have q219 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q217 q218 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q220 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q207 q219 q216
                                          have q221 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q75 (⟨0, 1, 999⟩) (⟨1, 0, 999⟩) rfl
                                          have q222 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q100 q221 q18
                                          have q223 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) q45 rfl
                                          have q224 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q75) rfl
                                          have q225 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps) q76
                                          have q226 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q223 q224 q225
                                          have q227 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q203 q226 (RankCircuits.Cash.L.negD _ _ _ q222 q220)
                                          have q228 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨3, 0, 0⟩) rfl
                                          have q229 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) q47 rfl
                                          have q230 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                          have q231 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 2⟩) (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) q230 rfl
                                          have q232 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q81) rfl
                                          have q233 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q231 q232 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          let q234 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q81
                                          have q235 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                            (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q234)
                                          have q236 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q229 q233 q235
                                          have q237 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) rfl
                                          have q238 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q81 (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
                                          have q239 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q237 q238 q18
                                          have q240 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q93 q239 q18
                                          let q241 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 2⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                            (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 2⟩ q81))
                                          have q242 := RankCircuits.Cash.L.negD _ _ _ q240 (@RankCircuits.Cash.L.topD ℝ q4 q241)
                                          have q243 := RankCircuits.Cash.L.posScaleD _ _ _ 7 q228 q236 q242
                                          have q244 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                          have q245 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q246 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q234 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                            (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q234 q245 (@RankCircuits.Cash.Proof.azl ℝ q4 q234)
                                          have q247 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q244 q246 (@RankCircuits.Cash.Proof.azl ℝ q4 q234)
                                          have q249 := fun (q186 : RankCircuits.Cash.L.D q76 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q77 q200 q202 q247 _ _ _ _ q186 q206 q227 q243 (@Eq.refl Bool true)
                                          have q251 := fun (q185 : RankCircuits.Cash.L.D q79 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q74 _ _ _ (RankCircuits.Cash.L.refute _ _ q249) (RankCircuits.Cash.L.refute _ _ q249) q185 rfl
                                          have q253 := fun (q182 : RankCircuits.Cash.L.D q175 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q184 _ 1 _ (RankCircuits.Cash.L.refute _ _ q251) (RankCircuits.Cash.L.packD _ _ q21) q182
                                            (@Eq.refl Bool true)
                                          have q254 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                          have q255 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q208) q74
                                          have q256 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q255 (@RankCircuits.Cash.Proof.normAtom ℝ q4 e.s) q184
                                          have q257 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q174 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q258 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Nat.cast e.d ^ 2 * e.s) q175 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q174) q256 q257
                                          have q259 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q258 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q260 := And.left (And.right (And.right (Env.Valid.scales v)))
                                          have q261 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q259 q260
                                          have q262 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q174 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q263 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q174) (RankCircuits.Cash.Proof.leaf
                                            ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q175 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q100 q262 q18
                                          have q264 := RankCircuits.Cash.L.negD _ _ 5 q263 (RankCircuits.Cash.L.packD _ _ q261)
                                          have q266 := fun (q173 : RankCircuits.Cash.L.D q177 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q178 q179 q181 (@RankCircuits.Cash.Proof.azr ℝ q4 q177) _ _ 6 _
                                            (RankCircuits.Cash.L.refute _ _ q253) q254 q264 q173 rfl
                                          have q267 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q176 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q268 := RankCircuits.Cash.L.negD _ _ _ q267 (RankCircuits.Cash.L.refute _ _ q266)
                                          let q269 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q176
                                          have q270 := @RankCircuits.Cash.L.unpackD ℝ q4 q269 RankCircuits.Cash.Proof.Kind.ge q268
                                          let q272 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q11)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q115)
                                          have q273 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
                                          have q274 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q275 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q179 q197 q122 q191 q273 q274
                                          have q276 := @RankCircuits.Cash.Proof.ajs ℝ q4 q38 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                          have q277 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                          have q278 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q277 q34 q18
                                          have q279 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q278 (@RankCircuits.Cash.Proof.azl ℝ q4 q167)
                                          have q280 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q15 q275 q119 q123 q276 q279
                                          have q281 := @RankCircuits.Cash.L.weaken ℝ _ q10 1 3 rfl (RankCircuits.Cash.L.refute _ _ q127)
                                          have q282 := RankCircuits.Cash.L.posScaleD _ _ _ _ q122 q123 q281
                                          have q283 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q115) rfl
                                          have q284 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q47 rfl
                                          have q285 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q11) rfl
                                          have q286 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q284 q285 (@RankCircuits.Cash.Proof.aj ℝ _ _ q12)
                                          have q287 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q12) q167
                                          have q288 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q286 q283 q287
                                          have q291 := fun (q271 : RankCircuits.Cash.L.D q272 3) => have q289 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q192 q288 q271 :); (RankCircuits.Cash.L.orClash _ _ _ _ q280 q282 q289 :)
                                          have q292 := @RankCircuits.Cash.L.unpackD ℝ q4 q272 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q291)
                                          have q293 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q270 (RankCircuits.Cash.Proof.heqMul _ _ _ q292 q288) (@RankCircuits.Cash.Proof.right1 ℝ _ _ q167 q269 _ _
                                            (@RankCircuits.Cash.Proof.aj ℝ _ q269 q167) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                          have q294 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨20409150282676, 0, 17856⟩) (⟨2, 0, 0⟩) (⟨20409150318390, 0, 17856⟩) rfl
                                          have q295 := @RankCircuits.Cash.Proof.aj ℝ q4 q85 (RankCircuits.Cash.Proof.leaf ⟨20409150318390, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                          have q296 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q294 q295
                                          let q297 := RankCircuits.Cash.Proof.node q85 (RankCircuits.Cash.Proof.leaf ⟨20409150318390, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                          have q298 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q296 (@RankCircuits.Cash.Proof.aj ℝ q4 q297 q114)
                                          let q299 := RankCircuits.Cash.Proof.node q297 q114
                                          have q300 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q298 (@RankCircuits.Cash.Proof.aj ℝ q4 q299 q12)
                                          let q301 := RankCircuits.Cash.Proof.node q299 q12
                                          have q302 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 176831812057913403171, 223212499999⟩ RankCircuits.Cash.Proof.eps) q301
                                          have q303 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q300 q302
                                          let q304 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q81
                                          have q305 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q166 (@RankCircuits.Cash.Proof.azr ℝ q4 q304)
                                          have q306 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q305 (@RankCircuits.Cash.Proof.aj ℝ q4 q269 q304)
                                          let q307 := RankCircuits.Cash.Proof.node q269 q304
                                          have q308 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 176831812057913403171, 223212499999⟩ RankCircuits.Cash.Proof.eps) q301) q307
                                          have q309 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q303 q306 q308
                                          have q311 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 20409149962472, 17856⟩) (⟨20409150318390, 0, 17856⟩) (⟨355918, 0, 17856⟩) rfl
                                          have q312 := @RankCircuits.Cash.Proof.aj ℝ q4 q85 (RankCircuits.Cash.Proof.leaf ⟨355918, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                          have q313 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q311 q312
                                          let q314 := RankCircuits.Cash.Proof.node q85 (RankCircuits.Cash.Proof.leaf ⟨355918, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                          have q315 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q313 (@RankCircuits.Cash.Proof.aj ℝ q4 q314 q114)
                                          let q316 := RankCircuits.Cash.Proof.node q314 q114
                                          let q317 := RankCircuits.Cash.Proof.node q70 q12
                                          have q318 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q315 (@RankCircuits.Cash.Proof.aj ℝ q4 q70 q12) (@RankCircuits.Cash.Proof.aj ℝ q4 q316 q317)
                                          have q319 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨176831811834700903171, 0, 223212499999⟩) (⟨0, 176831812057913403171, 223212499999⟩) (⟨0, 1, 0⟩) rfl
                                          have q320 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q69
                                          let q321 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q69
                                          have q322 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨176831811834700903171, 0, 223212499999⟩ RankCircuits.Cash.Proof.eps) q69 (RankCircuits.Cash.Proof.leaf
                                            ⟨0, 176831812057913403171, 223212499999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q321 q319 q320
                                          let q323 := RankCircuits.Cash.Proof.node q316 q317
                                          have q324 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q322 q318 (@RankCircuits.Cash.Proof.aj ℝ q4 q321 q323)
                                          have q325 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q321 q323) q307
                                          have q326 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q324 q325
                                          have q328 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 248775⟩) rfl
                                          have q329 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                          have q330 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q329 rfl
                                          have q331 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                          have q332 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨35714, 0, 0⟩) (⟨1, 0, 0⟩) (⟨35714, 0, 0⟩) q331 rfl
                                          have q333 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                                          have q334 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨35714, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                          have q335 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q333 q334
                                          have q336 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q41 q187 q192 q189 q330 q332 q335 (@Eq.refl Bool true)
                                          have q337 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨35714, 0, 0⟩) (⟨0, 35714, 0⟩) rfl
                                          have q338 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q333 q337 q18
                                          have q339 := RankCircuits.Cash.L.negD _ _ 1 q338 (RankCircuits.Cash.L.packD _ _ q336)
                                          have q340 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 248775⟩) (⟨1, 0, 0⟩) q47 rfl
                                          have q341 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 35714, 0⟩) (⟨1, 0, 248775⟩) (⟨0, 17857, 124387⟩) q230 rfl
                                          have q342 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q340 q341 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q343 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q328 q342 q339
                                          have q344 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 17857, 124387⟩) (⟨17857, 0, 124387⟩) rfl
                                          have q345 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q93 q344 q18
                                          have q346 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                            (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 124387⟩ (RankCircuits.Cash.Proof.pre
                                            (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                                            (RankCircuits.Cash.L.negD _ _ _ q345 q343)
                                          have q347 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨248776, 0, 17856⟩) rfl
                                          have q348 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨248776, 0, 17856⟩) (⟨0, 248776, 17856⟩) q47 rfl
                                          have q349 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 124387⟩) (⟨248776, 0, 17856⟩) (⟨2, 0, 0⟩) q230 rfl
                                          have q350 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q348 q349 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q351 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q346 q347 q350
                                          let q353 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q85 q8) q269
                                          have q354 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q84 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q355 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          let q356 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q84
                                          have q357 := @RankCircuits.Cash.Proof.both ℝ _ q356 q37 q85 q8 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q354 q355 q18
                                          have q358 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q357 (@RankCircuits.Cash.Proof.azl ℝ q4 q177)
                                          have q359 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q80 q14 q178 q184 (@RankCircuits.Cash.Proof.aj ℝ q4 q85 q8) q358
                                          have q360 := @RankCircuits.Cash.L.weaken ℝ _ q175 1 3 rfl (RankCircuits.Cash.L.refute _ _ q253)
                                          have q361 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q362 := @RankCircuits.Cash.Proof.both ℝ _ q85 q8 q356 q37 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q361 q33 q18
                                          have q363 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q176 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q364 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q85 q8) q269
                                            (RankCircuits.Cash.Proof.node q356 q37) q177 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q362 q363 q18
                                          have q366 := fun (q352 : RankCircuits.Cash.L.D q353 3) => RankCircuits.Cash.L.orClash _ _ _ _ q359 q360 (RankCircuits.Cash.L.negD _ _ _ q364 q352)
                                          have q367 := @RankCircuits.Cash.L.unpackD ℝ q4 q353 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q366)
                                          have q368 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q176) rfl
                                          have q369 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q84) (@Eq.refl Bool true)
                                          have q370 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q7) rfl
                                          have q371 := @RankCircuits.Cash.Proof.mulL ℝ _ q85 q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q356 q37 (RankCircuits.Cash.Proof.node q356 q37) q369 q370
                                            (@RankCircuits.Cash.Proof.aj ℝ q4 q356 q37)
                                          have q372 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q356 q37) q177
                                          have q373 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q371 q368 q372
                                          have q374 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q351 (RankCircuits.Cash.Proof.heqMul _ _ _ q367 q373) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q177 _ _ _
                                            (@RankCircuits.Cash.Proof.right0 ℝ _ q356 q37 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q356) (@RankCircuits.Cash.Proof.aj ℝ _ _ q37)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q177)
                                            (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                          have q377 := fun (q375 : RankCircuits.Cash.L.D q241 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q77 q200 q202 q247 _ _ _ _ (@RankCircuits.Cash.L.topD ℝ q4 q76) q206 q227
                                            (@RankCircuits.Cash.L.posScaleD ℝ _ _ _ _ 2 q228 q236 (@RankCircuits.Cash.L.negD ℝ _ q241 _ 1 q240 q375)) rfl
                                          have q378 := RankCircuits.Cash.L.negD _ _ _ q240 (RankCircuits.Cash.L.refute _ _ q377)
                                          have q379 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                            (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 2⟩
                                            (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                                            ⟨1, 0, 2⟩ q81))) RankCircuits.Cash.Proof.Kind.ge q378
                                          have q380 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨6, 0, 0⟩) rfl
                                          have q381 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) q47 rfl
                                          have q382 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 2⟩) (⟨6, 0, 0⟩) (⟨0, 2, 0⟩) q230 rfl
                                          have q383 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨6, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q81) rfl
                                          have q384 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q382 q383 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          let q385 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q81
                                          have q386 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                            (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q385)
                                          have q387 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q381 q384 q386
                                          have q388 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q379 q380 q387
                                          let q390 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q63
                                          let q391 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q113
                                          let q392 := RankCircuits.Cash.Proof.node q390 q391
                                          have q393 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q111
                                          have q394 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q180 (@RankCircuits.Cash.Proof.azl ℝ q4 q114)
                                          have q395 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q100 (@RankCircuits.Cash.Proof.azl ℝ q4 q63)
                                          have q396 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q113 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q397 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q395 q396 (@RankCircuits.Cash.Proof.azr ℝ q4 q63)
                                          have q398 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre e.s 2 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q399 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q398 (@RankCircuits.Cash.Proof.azr ℝ q4 q111)
                                          have q400 := RankCircuits.Cash.Proof.preB e.s _ _ _ 498 498 q45
                                          have q401 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q400 rfl
                                          have q402 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 498 2 q45) rfl
                                          have q403 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 996 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                            (RankCircuits.Cash.Proof.pre e.s 500 RankCircuits.Cash.Proof.eps))
                                          have q404 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q401 q402 q403
                                          have q405 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 2 498 q45) rfl
                                          have q406 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 2 2 q45) rfl
                                          have q407 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 500 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                            (RankCircuits.Cash.Proof.pre e.s 4 RankCircuits.Cash.Proof.eps))
                                          have q408 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q405 q406 q407
                                          have q409 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 996 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                            (RankCircuits.Cash.Proof.pre e.s 4 RankCircuits.Cash.Proof.eps))
                                          have q410 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre e.s 500 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q411 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q409 q410 (@RankCircuits.Cash.Proof.azr ℝ _ _)
                                          have q412 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q404 q408 q411
                                          have q414 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre e.s 2 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q415 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q414 (@RankCircuits.Cash.Proof.azr ℝ q4 q111)
                                          let q418 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 249 RankCircuits.Cash.Proof.eps)
                                          let q420 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 248 RankCircuits.Cash.Proof.eps)
                                          let q422 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 124 RankCircuits.Cash.Proof.eps)
                                          let q424 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 62 RankCircuits.Cash.Proof.eps)
                                          let q426 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 31 RankCircuits.Cash.Proof.eps)
                                          let q428 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 30 RankCircuits.Cash.Proof.eps)
                                          let q430 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 15 RankCircuits.Cash.Proof.eps)
                                          let q432 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 14 RankCircuits.Cash.Proof.eps)
                                          let q434 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 7 RankCircuits.Cash.Proof.eps)
                                          let q436 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 6 RankCircuits.Cash.Proof.eps)
                                          let q438 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 3 RankCircuits.Cash.Proof.eps)
                                          have q441 := fun (q439 : RankCircuits.Cash.L.D q57 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q59 1 1 _ (RankCircuits.Cash.L.packD _ _ q21) (RankCircuits.Cash.L.packD _ _ q21) q439 rfl
                                          have q443 := fun (q437 : RankCircuits.Cash.L.D q438 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q131 _ 1 _ (RankCircuits.Cash.L.refute _ _ q441) (RankCircuits.Cash.L.packD _ _ q21) q437 rfl
                                          have q445 := fun (q435 : RankCircuits.Cash.L.D q436 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q133 _ _ _ (RankCircuits.Cash.L.refute _ _ q443) (RankCircuits.Cash.L.refute _ _ q443) q435 rfl
                                          have q447 := fun (q433 : RankCircuits.Cash.L.D q434 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q135 _ 1 _ (RankCircuits.Cash.L.refute _ _ q445) (RankCircuits.Cash.L.packD _ _ q21) q433 rfl
                                          have q449 := fun (q431 : RankCircuits.Cash.L.D q432 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q137 _ _ _ (RankCircuits.Cash.L.refute _ _ q447) (RankCircuits.Cash.L.refute _ _ q447) q431 rfl
                                          have q451 := fun (q429 : RankCircuits.Cash.L.D q430 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q139 _ 1 _ (RankCircuits.Cash.L.refute _ _ q449) (RankCircuits.Cash.L.packD _ _ q21) q429 rfl
                                          have q453 := fun (q427 : RankCircuits.Cash.L.D q428 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q141 _ _ _ (RankCircuits.Cash.L.refute _ _ q451) (RankCircuits.Cash.L.refute _ _ q451) q427 rfl
                                          have q455 := fun (q425 : RankCircuits.Cash.L.D q426 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q143 _ 1 _ (RankCircuits.Cash.L.refute _ _ q453) (RankCircuits.Cash.L.packD _ _ q21) q425 rfl
                                          have q457 := fun (q423 : RankCircuits.Cash.L.D q424 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q145 _ _ _ (RankCircuits.Cash.L.refute _ _ q455) (RankCircuits.Cash.L.refute _ _ q455) q423 rfl
                                          have q459 := fun (q421 : RankCircuits.Cash.L.D q422 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q147 _ _ _ (RankCircuits.Cash.L.refute _ _ q457) (RankCircuits.Cash.L.refute _ _ q457) q421 rfl
                                          have q461 := fun (q419 : RankCircuits.Cash.L.D q420 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q150 _ _ _ (RankCircuits.Cash.L.refute _ _ q459) (RankCircuits.Cash.L.refute _ _ q459) q419 rfl
                                          have q463 := fun (q417 : RankCircuits.Cash.L.D q418 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q152 _ 1 _ (RankCircuits.Cash.L.refute _ _ q461) (RankCircuits.Cash.L.packD _ _ q21) q417 rfl
                                          have q465 := fun (q416 : RankCircuits.Cash.L.D q111 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q155 _ _ _ (RankCircuits.Cash.L.refute _ _ q463) (RankCircuits.Cash.L.refute _ _ q463) q416 rfl
                                          have q466 := RankCircuits.Cash.L.negD _ _ _ q414 (RankCircuits.Cash.L.refute _ _ q441)
                                          have q467 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          let q468 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q111) 1 RankCircuits.Cash.Proof.eps
                                          let q469 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q468
                                          have q470 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q467 (@RankCircuits.Cash.Proof.azl ℝ q4 q469)
                                          have q471 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q472 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q468 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          let q473 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q468
                                          have q474 := @RankCircuits.Cash.Proof.both ℝ _ q63 q473 q69 q469 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q471 q472 q18
                                          have q475 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.node q63 q473)
                                          have q477 := fun (q413 : RankCircuits.Cash.L.D q112 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q393 (RankCircuits.Cash.L.linkNeg _ _ _ q58 q414) q415 q470 _ 2 _ 7
                                            (RankCircuits.Cash.L.refute _ _ q465) q466 q413 (RankCircuits.Cash.L.negD _ _ _ q474 q475) (@Eq.refl Bool true)
                                          let q479 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q469
                                          let q480 := RankCircuits.Cash.Proof.node q479 q391
                                          have q481 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q418
                                          let q482 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q418) 1 RankCircuits.Cash.Proof.eps
                                          have q483 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q482 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q484 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q482 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          let q485 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q482
                                          let q486 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q482
                                          have q487 := @RankCircuits.Cash.Proof.left1 ℝ _ q469 q485 q486 RankCircuits.Cash.Proof.z q469 q484 (@RankCircuits.Cash.Proof.azr ℝ q4 q469)
                                          have q488 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q481 q393 q155 q483 q487
                                          have q489 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q488)
                                          have q490 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q468) (@Eq.refl Bool true)
                                          have q491 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q482) (@Eq.refl Bool true)
                                          have q492 := @RankCircuits.Cash.Proof.mulL ℝ _ q469 q485 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q473 q486 (RankCircuits.Cash.Proof.node q473 q486) q490 q491
                                            (@RankCircuits.Cash.Proof.aj ℝ q4 q473 q486)
                                          have q493 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q62) rfl
                                          have q494 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 128, 0⟩) (⟨256, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q7) rfl
                                          let q495 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q62
                                          let q496 := RankCircuits.Cash.Proof.leaf ⟨256, 0, 0⟩ q7
                                          have q497 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q493 q494 (@RankCircuits.Cash.Proof.aj ℝ q4 q495 q496)
                                          let q498 := RankCircuits.Cash.Proof.node q495 q473
                                          have q499 := @RankCircuits.Cash.Proof.aj ℝ q4 q498 (RankCircuits.Cash.Proof.node q486 q496)
                                          have q500 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q495 q473) (@RankCircuits.Cash.Proof.ajs ℝ q4 q496 q486) q499
                                          have q501 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q66 q497) (RankCircuits.Cash.Proof.heqMul _ _ _ q489 q492) q500
                                          have q502 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q430
                                          have q503 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q428
                                          let q504 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q430) 1 RankCircuits.Cash.Proof.eps
                                          have q505 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q504 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q506 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q504 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          let q507 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q428) 1 RankCircuits.Cash.Proof.eps
                                          let q508 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q507
                                          have q509 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q506 (@RankCircuits.Cash.Proof.azr ℝ q4 q508)
                                          have q510 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q502 q503 q141 q505 q509
                                          have q511 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q510)
                                          have q512 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q507) (@Eq.refl Bool true)
                                          have q513 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 16, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q504) (@Eq.refl Bool true)
                                          let q514 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q507
                                          have q515 := @RankCircuits.Cash.Proof.aj ℝ q4 q514 (RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q504)
                                          have q516 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q512 q513 q515
                                          let q518 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q504
                                          let q519 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q432) 1 RankCircuits.Cash.Proof.eps
                                          let q520 := RankCircuits.Cash.Proof.node q518 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q519) q37)
                                          have q521 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q432
                                          let q522 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q519
                                          have q523 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q519 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q524 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q519) q37 q522 q8 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q523 q355 q18
                                          have q525 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q524 (@RankCircuits.Cash.Proof.azr ℝ q4 q518)
                                          have q526 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q521 q14 q502 q139 (@RankCircuits.Cash.Proof.aj ℝ q4 q522 q8) q525
                                          have q527 := @RankCircuits.Cash.L.weaken ℝ _ q430 1 3 rfl (RankCircuits.Cash.L.refute _ _ q451)
                                          have q529 := fun (q517 : RankCircuits.Cash.L.D q520 3) => RankCircuits.Cash.L.orClash _ _ _ _ q526 q527 q517
                                          have q530 := @RankCircuits.Cash.L.unpackD ℝ q4 q520 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q529)
                                          have q531 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q504) rfl
                                          have q532 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q519) (@Eq.refl Bool true)
                                          have q533 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q7) rfl
                                          let q534 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q519
                                          let q535 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q7
                                          have q536 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q532 q533 (@RankCircuits.Cash.Proof.aj ℝ q4 q534 q535)
                                          have q537 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q504) (RankCircuits.Cash.Proof.node q534 q535)
                                          have q538 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q531 q536 q537
                                          have q539 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q511 q516) (RankCircuits.Cash.Proof.heqMul _ _ _ q530 q538)
                                            (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ q514 _ (@RankCircuits.Cash.Proof.left1 ℝ _ q514 _ _ _ q514 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q504 _ _ (@Eq.refl Bool true))
                                            (@RankCircuits.Cash.Proof.azr ℝ _ q514)) (@RankCircuits.Cash.Proof.aj ℝ _ q514 _))
                                          have q540 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q7 (⟨256, 0, 0⟩) (⟨32, 0, 0⟩) (⟨288, 0, 0⟩) rfl
                                          let q541 := RankCircuits.Cash.Proof.leaf ⟨288, 0, 0⟩ q7
                                          have q542 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q540 (@RankCircuits.Cash.Proof.aj ℝ q4 q534 q541)
                                          let q543 := RankCircuits.Cash.Proof.node q534 q541
                                          have q544 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q542 (@RankCircuits.Cash.Proof.aj ℝ q4 q486 q543)
                                          let q545 := RankCircuits.Cash.Proof.node q498 q514
                                          let q546 := RankCircuits.Cash.Proof.node q486 q543
                                          have q547 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q498 q514) q544 (@RankCircuits.Cash.Proof.aj ℝ q4 q545 q546)
                                          have q548 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q501 q539 q547
                                          have q549 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨15171142310128622491549, 0, 31887499999⟩) rfl
                                          have q550 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨15171142310128622491549, 0, 31887499999⟩) (⟨15171142310128622491549, 0, 31887499999⟩) q45 rfl
                                          have q551 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨15171142310128622491549, 0, 31887499999⟩) (⟨0, 1750986518188568, 2550⟩) q47 rfl
                                          have q552 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q550 q551 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q553 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q51 q549 q552
                                          have q554 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨15171142310128622491549, 0, 31887499999⟩ RankCircuits.Cash.Proof.eps) q545
                                          have q555 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1750986518188568, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q546
                                          have q556 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨15171142310128622491549, 0, 31887499999⟩ RankCircuits.Cash.Proof.eps) q545)
                                            (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1750986518188568, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q546)
                                          have q557 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q554 q555 q556
                                          have q558 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q553 q548 q557
                                          have q559 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨497, 0, 0⟩) (⟨497, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q84) rfl
                                          have q560 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨497, 0, 0⟩) (⟨0, 994, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q81) rfl
                                          let q561 := RankCircuits.Cash.Proof.leaf ⟨497, 0, 0⟩ q84
                                          let q562 := RankCircuits.Cash.Proof.leaf ⟨0, 994, 0⟩ q81
                                          have q563 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q559 q560 (@RankCircuits.Cash.Proof.aj ℝ q4 q561 q562)
                                          have q564 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨15171142310160509991549, 0, 31887499999⟩) rfl
                                          have q565 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨15171142310160509991549, 0, 31887499999⟩) (⟨0, 15171142310160509991549, 31887499999⟩) q45 rfl
                                          have q566 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨15171142310160509991549, 0, 31887499999⟩) (⟨1750986543453644, 0, 2550⟩) q47 rfl
                                          have q567 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q565 q566 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q568 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q103 q564 q567
                                          have q569 := @RankCircuits.Cash.Proof.aj ℝ q4 q561 (RankCircuits.Cash.Proof.leaf ⟨1750986543453644, 0, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                          let q570 := RankCircuits.Cash.Proof.node q561 (RankCircuits.Cash.Proof.leaf ⟨1750986543453644, 0, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                          have q571 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 15171142310160509991549, 31887499999⟩ RankCircuits.Cash.Proof.eps) q570
                                          have q572 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q569 q571
                                          have q573 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 15171142310160509991549, 31887499999⟩ RankCircuits.Cash.Proof.eps) q570) q562
                                          have q574 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q572 q573
                                          have q575 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q88 q563) q568 q574
                                          have q576 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q422
                                          have q577 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q420
                                          let q578 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q422) 1 RankCircuits.Cash.Proof.eps
                                          have q579 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q578 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q580 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q578 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          let q581 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q420) 1 RankCircuits.Cash.Proof.eps
                                          let q582 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q581
                                          have q583 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q580 (@RankCircuits.Cash.Proof.azr ℝ q4 q582)
                                          have q584 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q576 q577 q150 q579 q583
                                          have q585 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q584)
                                          have q586 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q581) (@Eq.refl Bool true)
                                          have q587 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q578) (@Eq.refl Bool true)
                                          let q588 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q581
                                          let q589 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q578
                                          have q590 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q586 q587 (@RankCircuits.Cash.Proof.aj ℝ q4 q588 q589)
                                          let q593 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q426) 1 RankCircuits.Cash.Proof.eps
                                          let q594 := RankCircuits.Cash.Proof.node q508 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q593) q8)
                                          have q595 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q426
                                          have q596 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q507 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          let q597 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q593
                                          have q598 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q355 (@RankCircuits.Cash.Proof.azr ℝ q4 q597)
                                          have q599 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q596 q598 (@RankCircuits.Cash.Proof.azl ℝ q4 q597)
                                          have q600 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q503 q14 q595 q143 (@RankCircuits.Cash.Proof.aj ℝ q4 q508 q8) q599
                                          have q601 := @RankCircuits.Cash.L.weaken ℝ _ q426 1 3 rfl (RankCircuits.Cash.L.refute _ _ q455)
                                          have q602 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q507 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q603 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q593 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q604 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q603 q33 q18
                                          have q605 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q602 q604 q18
                                          have q607 := fun (q592 : RankCircuits.Cash.L.D q594 3) => RankCircuits.Cash.L.orClash _ _ _ _ q600 q601 (RankCircuits.Cash.L.negD _ _ _ q605 q592)
                                          have q608 := @RankCircuits.Cash.L.unpackD ℝ q4 q594 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q607)
                                          have q609 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q507) rfl
                                          have q610 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q593) rfl
                                          have q611 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q7) rfl
                                          have q612 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q610 q611 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          let q613 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q507
                                          let q614 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q593
                                          let q615 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q7
                                          have q616 := @RankCircuits.Cash.Proof.aj ℝ q4 q613 (RankCircuits.Cash.Proof.node q614 q615)
                                          have q617 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q609 q612 q616
                                          let q618 := RankCircuits.Cash.Proof.node q114 q588
                                          let q619 := RankCircuits.Cash.Proof.node q618 q614
                                          have q620 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q618 q614) (@RankCircuits.Cash.Proof.aj ℝ q4 q619 q615)
                                          let q621 := RankCircuits.Cash.Proof.node q619 q615
                                          have q622 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q620 (@RankCircuits.Cash.Proof.aj ℝ q4 q613 q621)
                                          have q623 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q613 q621) (RankCircuits.Cash.Proof.node q589 q116)
                                          have q624 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q622 q623
                                          have q626 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 15171142310160509991549, 31887499999⟩ RankCircuits.Cash.Proof.eps) q613
                                          let q627 := RankCircuits.Cash.Proof.node q570 q619
                                          have q628 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q570 q619) (@RankCircuits.Cash.Proof.aj ℝ q4 q627 q615)
                                          let q629 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 15171142310160509991549, 31887499999⟩ RankCircuits.Cash.Proof.eps) q613
                                          let q630 := RankCircuits.Cash.Proof.node q627 q615
                                          have q631 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q626 q628 (@RankCircuits.Cash.Proof.aj ℝ q4 q629 q630)
                                          let q632 := RankCircuits.Cash.Proof.node q562 q116
                                          have q633 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q562 q116) (@RankCircuits.Cash.Proof.aj ℝ q4 q589 q632)
                                          have q634 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q629 q630) (RankCircuits.Cash.Proof.node q589 q632)
                                          have q635 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q631 q633 q634
                                          let q638 := RankCircuits.Cash.Proof.node q582 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q482) q8)
                                          have q639 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q581 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          let q640 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q482
                                          have q641 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q355 (@RankCircuits.Cash.Proof.azr ℝ q4 q640)
                                          have q642 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q639 q641 (@RankCircuits.Cash.Proof.azl ℝ q4 q640)
                                          have q643 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q577 q14 q481 q152 (@RankCircuits.Cash.Proof.aj ℝ q4 q582 q8) q642
                                          have q644 := @RankCircuits.Cash.L.weaken ℝ _ q418 1 3 rfl (RankCircuits.Cash.L.refute _ _ q463)
                                          have q645 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q581 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q646 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q482 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q647 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q482) q8 q640 q37 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q646 q33 q18
                                          have q648 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q645 q647 q18
                                          have q650 := fun (q637 : RankCircuits.Cash.L.D q638 3) => RankCircuits.Cash.L.orClash _ _ _ _ q643 q644 (RankCircuits.Cash.L.negD _ _ _ q648 q637)
                                          have q651 := @RankCircuits.Cash.L.unpackD ℝ q4 q638 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q650)
                                          have q652 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q581) rfl
                                          have q653 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q482) rfl
                                          have q654 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q7) rfl
                                          have q655 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q482) q8 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q485 q70
                                            (RankCircuits.Cash.Proof.node q485 q70) q653 q654 (@RankCircuits.Cash.Proof.aj ℝ q4 q485 q70)
                                          let q656 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q581
                                          have q657 := @RankCircuits.Cash.Proof.aj ℝ q4 q656 (RankCircuits.Cash.Proof.node q485 q70)
                                          have q658 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q652 q655 q657
                                          let q660 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q438) 1 RankCircuits.Cash.Proof.eps
                                          let q661 := RankCircuits.Cash.Proof.node q63 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q660) q8)
                                          have q662 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q438
                                          have q663 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q58 q14 q662 q131 (@RankCircuits.Cash.Proof.aj ℝ q4 q63 q8) (@RankCircuits.Cash.Proof.both ℝ _ q69 _ q63 q8 _ _ _ q467
                                            (@RankCircuits.Cash.Proof.left1 ℝ _ _ q37 q8 _ _ q355 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.azl ℝ _ _))
                                          have q664 := @RankCircuits.Cash.L.weaken ℝ _ q438 1 3 rfl (RankCircuits.Cash.L.refute _ _ q443)
                                          have q665 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q660 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q666 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q665 q33 q18
                                          have q667 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q471 q666 q18
                                          have q669 := fun (q659 : RankCircuits.Cash.L.D q661 3) => RankCircuits.Cash.L.orClash _ _ _ _ q663 q664 (RankCircuits.Cash.L.negD _ _ _ q667 q659)
                                          have q670 := @RankCircuits.Cash.L.unpackD ℝ q4 q661 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q669)
                                          have q671 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q62) rfl
                                          have q672 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q660) rfl
                                          have q673 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q7) rfl
                                          have q674 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q672 q673 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          let q675 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q62
                                          let q676 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q660
                                          have q677 := @RankCircuits.Cash.Proof.aj ℝ q4 q675 (RankCircuits.Cash.Proof.node q676 (RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q7))
                                          have q678 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q671 q674 q677
                                          have q679 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q7 (⟨2, 0, 0⟩) (⟨128, 0, 0⟩) (⟨130, 0, 0⟩) rfl
                                          let q680 := RankCircuits.Cash.Proof.node q485 q676
                                          let q681 := RankCircuits.Cash.Proof.leaf ⟨130, 0, 0⟩ q7
                                          have q682 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q485 q676) q679 (@RankCircuits.Cash.Proof.aj ℝ q4 q680 q681)
                                          let q683 := RankCircuits.Cash.Proof.node q680 q681
                                          have q684 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q682 (@RankCircuits.Cash.Proof.aj ℝ q4 q656 q683)
                                          have q685 := @RankCircuits.Cash.Proof.aj ℝ q4 q675 (RankCircuits.Cash.Proof.node q656 q683)
                                          have q686 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q684 q685
                                          have q687 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q651 q658) (RankCircuits.Cash.Proof.heqMul _ _ _ q670 q678) q686
                                          have q688 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q434
                                          let q689 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q434) 1 RankCircuits.Cash.Proof.eps
                                          have q690 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q689 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q691 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q689 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q692 := @RankCircuits.Cash.Proof.left1 ℝ _ q522 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q689) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q689) RankCircuits.Cash.Proof.z q522 q691
                                            (@RankCircuits.Cash.Proof.azr ℝ q4 q522)
                                          have q693 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q688 q521 q137 q690 q692
                                          have q694 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q693)
                                          have q695 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q519) rfl
                                          have q696 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 32, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q689) (@Eq.refl Bool true)
                                          let q697 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q519
                                          let q698 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q689
                                          have q699 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q695 q696 (@RankCircuits.Cash.Proof.aj ℝ q4 q697 q698)
                                          have q700 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨497, 0, 0⟩) rfl
                                          have q701 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨497, 0, 0⟩) (⟨0, 497, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q176) rfl
                                          have q702 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q270 q700 q701
                                          let q703 := RankCircuits.Cash.Proof.leaf ⟨0, 497, 0⟩ q176
                                          have q704 := @RankCircuits.Cash.Proof.aj ℝ q4 q697 (RankCircuits.Cash.Proof.node q703 q698)
                                          have q705 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q698 q703) q704
                                          have q706 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q694 q699) q702 q705
                                          have q707 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q706 (RankCircuits.Cash.Proof.heqMul _ _ _ q292 q288) (@RankCircuits.Cash.Proof.both ℝ _ q697 _ _ q167 _ _ _
                                            (@RankCircuits.Cash.Proof.right1 ℝ _ _ q12 q697 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q697 q12) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.left1 ℝ _ q703 q698 q167 _ _
                                            (@RankCircuits.Cash.Proof.aj ℝ _ q698 q167) (@RankCircuits.Cash.Proof.aj ℝ _ q703 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                          have q708 := @RankCircuits.Cash.Proof.ajs ℝ q4 q656 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                          let q709 := RankCircuits.Cash.Proof.node q697 q681
                                          have q710 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q681 q697) (@RankCircuits.Cash.Proof.aj ℝ q4 q709 q12)
                                          let q711 := RankCircuits.Cash.Proof.node q709 q12
                                          have q712 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q710 (@RankCircuits.Cash.Proof.aj ℝ q4 q680 q711)
                                          let q713 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q656
                                          let q714 := RankCircuits.Cash.Proof.node q680 q711
                                          have q715 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q708 q712 (@RankCircuits.Cash.Proof.aj ℝ q4 q713 q714)
                                          let q716 := RankCircuits.Cash.Proof.node q713 q714
                                          have q717 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q715 (@RankCircuits.Cash.Proof.aj ℝ q4 q675 q716)
                                          have q718 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q675 q716) (RankCircuits.Cash.Proof.node q703 (RankCircuits.Cash.Proof.node q698 q167))
                                          have q719 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q717 q718
                                          have q720 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q687 q707 q719
                                          have q721 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1750986543453644, 0, 2550⟩) (⟨2, 0, 0⟩) (⟨1750986543458746, 0, 2550⟩) rfl
                                          have q722 := @RankCircuits.Cash.Proof.aj ℝ q4 q561 (RankCircuits.Cash.Proof.leaf ⟨1750986543458746, 0, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                          have q723 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q721 q722
                                          have q724 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q581 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q725 := @RankCircuits.Cash.Proof.left1 ℝ _ q114 q588 q656 RankCircuits.Cash.Proof.z q114 q724 (@RankCircuits.Cash.Proof.azr ℝ q4 q114)
                                          let q726 := RankCircuits.Cash.Proof.node q114 q614
                                          have q727 := @RankCircuits.Cash.Proof.left0 ℝ _ q618 q614 q656 q114 q726 q725 (@RankCircuits.Cash.Proof.aj ℝ q4 q114 q614)
                                          let q728 := RankCircuits.Cash.Proof.node q561 (RankCircuits.Cash.Proof.leaf ⟨1750986543458746, 0, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                          have q729 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q723 q727 (@RankCircuits.Cash.Proof.aj ℝ q4 q728 q726)
                                          have q730 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q7 (⟨16, 0, 0⟩) (⟨130, 0, 0⟩) (⟨146, 0, 0⟩) rfl
                                          let q731 := RankCircuits.Cash.Proof.leaf ⟨146, 0, 0⟩ q7
                                          have q732 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q730 (@RankCircuits.Cash.Proof.aj ℝ q4 q697 q731)
                                          let q733 := RankCircuits.Cash.Proof.node q697 q731
                                          have q734 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q732 (@RankCircuits.Cash.Proof.aj ℝ q4 q733 q12)
                                          let q735 := RankCircuits.Cash.Proof.node q733 q12
                                          have q736 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q734 (@RankCircuits.Cash.Proof.aj ℝ q4 q680 q735)
                                          have q737 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q729 q736 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          let q738 := RankCircuits.Cash.Proof.node q675 q613
                                          have q739 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 15171142310160509991549, 31887499999⟩ RankCircuits.Cash.Proof.eps) q738
                                          have q740 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q613 q675) q739
                                          have q741 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 15171142310160509991549, 31887499999⟩ RankCircuits.Cash.Proof.eps) q738)
                                            (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q728 q726) (RankCircuits.Cash.Proof.node q680 q735))
                                          have q742 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q740 q737 q741
                                          have q743 := @RankCircuits.Cash.Proof.left1 ℝ _ q562 q116 q167 RankCircuits.Cash.Proof.z q562 q166 (@RankCircuits.Cash.Proof.azr ℝ q4 q562)
                                          let q744 := RankCircuits.Cash.Proof.node q698 q562
                                          have q745 := @RankCircuits.Cash.Proof.right1 ℝ _ q698 q167 q632 q562 q744 q743 (@RankCircuits.Cash.Proof.aj ℝ q4 q698 q562)
                                          let q746 := RankCircuits.Cash.Proof.node q703 q589
                                          have q747 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q589 q703) q745 (@RankCircuits.Cash.Proof.aj ℝ q4 q746 q744)
                                          have q748 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q742 q747 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q750 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨15171142310128622491549, 0, 31887499999⟩) (⟨0, 15171142310160509991549, 31887499999⟩) (⟨0, 1, 0⟩) rfl
                                          have q751 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q62 (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) rfl
                                          have q752 := @RankCircuits.Cash.Proof.left0 ℝ _ q495 q473 q675 RankCircuits.Cash.Proof.z q473 q751 (@RankCircuits.Cash.Proof.azl ℝ q4 q473)
                                          have q753 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q507 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                                          have q754 := @RankCircuits.Cash.Proof.both ℝ _ q498 q514 q675 q613 q473 RankCircuits.Cash.Proof.z q473 q752 q753 (@RankCircuits.Cash.Proof.azr ℝ q4 q473)
                                          have q755 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q473
                                          have q756 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨15171142310128622491549, 0, 31887499999⟩ RankCircuits.Cash.Proof.eps) q545 (RankCircuits.Cash.Proof.leaf
                                            ⟨0, 15171142310160509991549, 31887499999⟩ RankCircuits.Cash.Proof.eps) q738 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q473 (RankCircuits.Cash.Proof.node
                                            (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q473) q750 q754 q755
                                          have q757 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q482 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                          have q758 := @RankCircuits.Cash.Proof.right0 ℝ _ q485 q676 q486 RankCircuits.Cash.Proof.z q676 q757 (@RankCircuits.Cash.Proof.azl ℝ q4 q676)
                                          have q759 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q519 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                          have q760 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q7 (⟨288, 0, 0⟩) (⟨146, 0, 0⟩) (⟨434, 0, 0⟩) rfl
                                          let q761 := RankCircuits.Cash.Proof.leaf ⟨434, 0, 0⟩ q7
                                          have q762 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q759 q760 (@RankCircuits.Cash.Proof.azl ℝ q4 q761)
                                          have q763 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q762 (@RankCircuits.Cash.Proof.aj ℝ q4 q761 q12)
                                          let q764 := RankCircuits.Cash.Proof.node q761 q12
                                          have q765 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q758 q763 (@RankCircuits.Cash.Proof.aj ℝ q4 q676 q764)
                                          have q766 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1750986518188568, 2550⟩) (⟨1750986543458746, 0, 2550⟩) (⟨25270178, 0, 2550⟩) rfl
                                          have q767 := @RankCircuits.Cash.Proof.aj ℝ q4 q561 (RankCircuits.Cash.Proof.leaf ⟨25270178, 0, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                          have q768 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q766 q767
                                          let q769 := RankCircuits.Cash.Proof.node q561 (RankCircuits.Cash.Proof.leaf ⟨25270178, 0, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                          have q770 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q768 (@RankCircuits.Cash.Proof.aj ℝ q4 q769 q726)
                                          let q771 := RankCircuits.Cash.Proof.node q769 q726
                                          let q772 := RankCircuits.Cash.Proof.node q676 q764
                                          have q773 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q770 q765 (@RankCircuits.Cash.Proof.aj ℝ q4 q771 q772)
                                          have q774 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q756 q773 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q775 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q473)
                                            (RankCircuits.Cash.Proof.node q771 q772)) (RankCircuits.Cash.Proof.node q746 q744)
                                          have q776 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q774 q775
                                          have q778 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl
                                          have q779 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q424
                                          have q780 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q593 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q781 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q593 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          let q782 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q424) 1 RankCircuits.Cash.Proof.eps
                                          let q783 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q782
                                          have q784 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q781 (@RankCircuits.Cash.Proof.azl ℝ q4 q783)
                                          have q785 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q595 q779 q145 q780 q784
                                          have q786 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q782 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q787 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q781 q786 q18
                                          have q788 := RankCircuits.Cash.L.negD _ _ 4 q787 (RankCircuits.Cash.L.packD _ _ q785)
                                          have q789 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q593) rfl
                                          have q790 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q782) rfl
                                          have q791 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q789 q790 (@RankCircuits.Cash.Proof.aj ℝ _ q597 _)
                                          have q792 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q778 q791 q788
                                          have q793 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q597 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q782)) RankCircuits.Cash.Proof.Kind.eq q792
                                          have q794 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q593) rfl
                                          have q795 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨16, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q782) rfl
                                          have q796 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q794 q795 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q797 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨17663096, 0, 2550⟩) rfl
                                          have q798 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨17663096, 0, 2550⟩) (⟨0, 17663096, 2550⟩) q47 rfl
                                          have q799 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 124387⟩) (⟨17663096, 0, 2550⟩) (⟨994, 0, 0⟩) q230 rfl
                                          have q800 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q798 q799 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q801 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q346 q797 q800
                                          let q802 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q593
                                          have q803 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 17663096, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q802
                                          let q804 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q782
                                          have q805 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨994, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q804
                                          let q806 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨994, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q804
                                          have q807 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 17663096, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                            (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q802) q806
                                          have q808 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q803 q805 q807
                                          have q809 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q801 (RankCircuits.Cash.Proof.heqMul _ _ _ q793 q796) q808
                                          have q810 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 497, 0⟩) (⟨497, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q176) rfl
                                          have q811 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 497, 0⟩) (⟨0, 497, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q84) rfl
                                          have q812 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 497, 0⟩) (⟨0, 497, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q7) rfl
                                          let q813 := RankCircuits.Cash.Proof.leaf ⟨0, 497, 0⟩ q84
                                          let q814 := RankCircuits.Cash.Proof.leaf ⟨0, 497, 0⟩ q7
                                          have q815 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q811 q812 (@RankCircuits.Cash.Proof.aj ℝ q4 q813 q814)
                                          let q816 := RankCircuits.Cash.Proof.leaf ⟨497, 0, 0⟩ q176
                                          have q817 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q813 q814) q816
                                          have q818 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q815 q810 q817
                                          have q819 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 17663096, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q813
                                          let q820 := RankCircuits.Cash.Proof.node q813 (RankCircuits.Cash.Proof.leaf ⟨0, 17663096, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                          have q821 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q819 (@RankCircuits.Cash.Proof.aj ℝ q4 q820 q802)
                                          let q822 := RankCircuits.Cash.Proof.node q820 q802
                                          have q823 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q821 (@RankCircuits.Cash.Proof.aj ℝ q4 q822 q814)
                                          let q824 := RankCircuits.Cash.Proof.node q822 q814
                                          have q825 := @RankCircuits.Cash.Proof.aj ℝ q4 q824 (RankCircuits.Cash.Proof.node q806 q816)
                                          have q826 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q823 (@RankCircuits.Cash.Proof.aj ℝ q4 q806 q816) q825
                                          have q827 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q809 (RankCircuits.Cash.Proof.heqMul _ _ _ q367 q818) q826
                                          have q828 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q782 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q829 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q782 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q830 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q578)
                                          have q831 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q829 q830
                                          have q832 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q779 q576 q147 q828 q831
                                          have q833 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q578 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q834 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q782) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q578) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q782)
                                            (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q578) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q829 q833 q18
                                          have q835 := RankCircuits.Cash.L.negD _ _ 4 q834 (RankCircuits.Cash.L.packD _ _ q832)
                                          have q836 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q782) rfl
                                          have q837 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q578) rfl
                                          let q838 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q578
                                          have q839 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q836 q837 (@RankCircuits.Cash.Proof.aj ℝ q4 q783 q838)
                                          have q840 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q778 q839 q835
                                          have q841 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q783 q838) RankCircuits.Cash.Proof.Kind.eq q840
                                          have q842 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q782) rfl
                                          have q843 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨8, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q578) rfl
                                          let q844 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q578
                                          have q845 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q782) q844
                                          have q846 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q842 q843 q845
                                          have q847 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q782 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                          have q848 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨994, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                          have q849 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q847 q848
                                          have q850 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨994, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q816
                                          have q851 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q849 q850
                                          let q852 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨994, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q816
                                          have q853 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q851 (@RankCircuits.Cash.Proof.aj ℝ q4 q852 q844)
                                          have q854 := @RankCircuits.Cash.Proof.aj ℝ q4 q824 (RankCircuits.Cash.Proof.node q852 q844)
                                          have q855 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q853 q854
                                          have q856 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q827 (RankCircuits.Cash.Proof.heqMul _ _ _ q841 q846) q855
                                          have q857 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q436
                                          have q858 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q660 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q859 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q660 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          let q860 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q436) 1 RankCircuits.Cash.Proof.eps
                                          let q861 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q860
                                          have q862 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q859 (@RankCircuits.Cash.Proof.azl ℝ q4 q861)
                                          have q863 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q662 q857 q133 q858 q862
                                          have q864 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q860 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q865 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q859 q864 q18
                                          have q866 := RankCircuits.Cash.L.negD _ _ 4 q865 (RankCircuits.Cash.L.packD _ _ q863)
                                          have q867 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q660) rfl
                                          have q868 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q860) rfl
                                          have q869 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q867 q868 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q870 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q778 q869 q866
                                          have q871 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q660) (RankCircuits.Cash.Proof.leaf
                                            ⟨0, 1, 1⟩ q860)) RankCircuits.Cash.Proof.Kind.eq q870
                                          have q872 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q660) rfl
                                          have q873 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨128, 0, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q860) rfl
                                          have q874 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q872 q873 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          let q876 := RankCircuits.Cash.Proof.node q8 (RankCircuits.Cash.Proof.node q861 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q689))
                                          have q877 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q860 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q878 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q689)
                                          have q879 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q877 q878
                                          have q880 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q355 q879 q878
                                          have q881 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q857 q14 q688 q135 (@RankCircuits.Cash.Proof.ajs ℝ q4 q861 q8) q880
                                          have q882 := @RankCircuits.Cash.L.weaken ℝ _ q434 1 3 rfl (RankCircuits.Cash.L.refute _ _ q447)
                                          have q883 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q689 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q884 := @RankCircuits.Cash.Proof.both ℝ _ q861 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q689) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q860) (RankCircuits.Cash.Proof.leaf
                                            ⟨1, 0, 0⟩ q689) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q864 q883 q18
                                          have q885 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q33 q884 q18
                                          have q887 := fun (q875 : RankCircuits.Cash.L.D q876 3) => RankCircuits.Cash.L.orClash _ _ _ _ q881 q882 (RankCircuits.Cash.L.negD _ _ _ q885 q875)
                                          have q888 := @RankCircuits.Cash.L.unpackD ℝ q4 q876 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q887)
                                          have q889 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q7) rfl
                                          have q890 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q860) rfl
                                          have q891 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q689) rfl
                                          let q892 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q860
                                          let q893 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q689
                                          have q894 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q890 q891 (@RankCircuits.Cash.Proof.aj ℝ q4 q892 q893)
                                          have q895 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q7) (RankCircuits.Cash.Proof.node q892 q893)
                                          have q896 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q889 q894 q895
                                          have q897 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q871 q874) (RankCircuits.Cash.Proof.heqMul _ _ _ q888 q896)
                                            (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ q893 _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.right0 ℝ _ q892 q893 _ _ q893 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q860 _ _
                                            (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q893)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q893))
                                          have q898 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2982, 0, 0⟩) rfl
                                          have q899 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2982, 0, 0⟩) (⟨0, 2982, 0⟩) q47 rfl
                                          have q900 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 2⟩) (⟨2982, 0, 0⟩) (⟨0, 994, 0⟩) q230 rfl
                                          have q901 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨2982, 0, 0⟩) (⟨994, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q81) rfl
                                          have q902 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q900 q901 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          let q903 := RankCircuits.Cash.Proof.leaf ⟨994, 0, 0⟩ q81
                                          let q904 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 994, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q903
                                          have q905 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 2982, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q904
                                          have q906 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q899 q902 q905
                                          have q907 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q379 q898 q906
                                          have q909 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 2982, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q391
                                          let q910 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2982, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q391
                                          have q911 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q909 (@RankCircuits.Cash.Proof.aj ℝ q4 q479 q910)
                                          have q912 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q479 q910) q904
                                          have q913 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q911 q912
                                          have q916 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 17663096, 2550⟩) (⟨0, 2982, 0⟩) (⟨0, 25270178, 2550⟩) rfl
                                          have q917 := @RankCircuits.Cash.Proof.aj ℝ q4 q813 (RankCircuits.Cash.Proof.leaf ⟨0, 25270178, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                          have q918 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q916 q917
                                          let q919 := RankCircuits.Cash.Proof.node q813 (RankCircuits.Cash.Proof.leaf ⟨0, 25270178, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                          let q920 := RankCircuits.Cash.Proof.node q391 q802
                                          have q921 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q918 (@RankCircuits.Cash.Proof.ajs ℝ q4 q802 q391) (@RankCircuits.Cash.Proof.aj ℝ q4 q919 q920)
                                          have q922 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q7 (⟨0, 497, 0⟩) (⟨64, 0, 0⟩) (⟨0, 433, 0⟩) rfl
                                          let q923 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q660
                                          let q924 := RankCircuits.Cash.Proof.leaf ⟨0, 433, 0⟩ q7
                                          have q925 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q922 (@RankCircuits.Cash.Proof.aj ℝ q4 q923 q924)
                                          let q926 := RankCircuits.Cash.Proof.node q919 q920
                                          let q927 := RankCircuits.Cash.Proof.node q923 q924
                                          have q928 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q921 q925 (@RankCircuits.Cash.Proof.aj ℝ q4 q926 q927)
                                          have q929 := @RankCircuits.Cash.Proof.aj ℝ q4 q479 (RankCircuits.Cash.Proof.node q926 q927)
                                          have q930 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q928 q929
                                          have q931 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨994, 0, 0⟩) (⟨0, 994, 0⟩) rfl
                                          have q932 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨994, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q816 (RankCircuits.Cash.Proof.leaf ⟨0, 994, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                            (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q816 q931 (@RankCircuits.Cash.Proof.azl ℝ q4 q816)
                                          have q933 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q932 (@RankCircuits.Cash.Proof.aj ℝ q4 q816 q844)
                                          have q934 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q816 q844) (RankCircuits.Cash.Proof.node q893 q903)
                                          have q935 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q933 q934
                                          have q936 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q930 q935 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q938 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q180 q472 q18
                                          have q939 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q113 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q940 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q593 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                                          have q941 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q939 q940 q18
                                          have q942 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q84 (⟨497, 0, 0⟩) (⟨0, 497, 0⟩) rfl
                                          have q943 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨25270178, 0, 2550⟩) (⟨0, 25270178, 2550⟩) rfl
                                          have q944 := @RankCircuits.Cash.Proof.both ℝ _ q561 (RankCircuits.Cash.Proof.leaf ⟨25270178, 0, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q813 (RankCircuits.Cash.Proof.leaf ⟨0, 25270178, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                            (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q942 q943 q18
                                          have q945 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q944 q941 q18
                                          have q946 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q660 (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) rfl
                                          have q947 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q7 (⟨434, 0, 0⟩) (⟨0, 433, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q948 := @RankCircuits.Cash.Proof.left0 ℝ _ q761 q12 q924 q8 q13 q947 (@RankCircuits.Cash.Proof.aj ℝ q4 q8 q12)
                                          have q949 := @RankCircuits.Cash.Proof.both ℝ _ q676 q764 q923 q924 RankCircuits.Cash.Proof.z q13 q13 q946 q948 (@RankCircuits.Cash.Proof.azl ℝ q4 q13)
                                          have q950 := @RankCircuits.Cash.Proof.both ℝ _ q771 q772 q926 q927 RankCircuits.Cash.Proof.z q13 q13 q945 q949 (@RankCircuits.Cash.Proof.azl ℝ q4 q13)
                                          have q951 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q938 q950 (@RankCircuits.Cash.Proof.azl ℝ q4 q13)
                                          have q952 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q176 (⟨0, 497, 0⟩) (⟨497, 0, 0⟩) rfl
                                          have q953 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q578 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                          have q954 := @RankCircuits.Cash.Proof.both ℝ _ q703 q589 q816 q844 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q952 q953 q18
                                          have q955 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q689 (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
                                          have q956 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q81 (⟨0, 994, 0⟩) (⟨994, 0, 0⟩) rfl
                                          have q957 := @RankCircuits.Cash.Proof.both ℝ _ q698 q562 q893 q903 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q955 q956 q18
                                          have q958 := @RankCircuits.Cash.Proof.both ℝ _ q746 q744 (RankCircuits.Cash.Proof.node q816 q844)
                                            (RankCircuits.Cash.Proof.node q893 q903) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q954 q957 q18
                                          have q959 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q951 q958 (@RankCircuits.Cash.Proof.azr ℝ q4 q13)
                                          have q961 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q962 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q355 q961 q18
                                          have q969 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 248776, 17856⟩) (⟨0, 6, 0⟩) (⟨0, 355918, 17856⟩) rfl
                                          have q970 := @RankCircuits.Cash.Proof.aj ℝ q4 q356 (RankCircuits.Cash.Proof.leaf ⟨0, 355918, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                          have q971 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q969 q970
                                          let q972 := RankCircuits.Cash.Proof.node q356 (RankCircuits.Cash.Proof.leaf ⟨0, 355918, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                          have q973 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q971 (@RankCircuits.Cash.Proof.aj ℝ q4 q972 q391)
                                          let q974 := RankCircuits.Cash.Proof.node q972 q391
                                          have q975 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q973 (@RankCircuits.Cash.Proof.aj ℝ q4 q974 q37)
                                          let q976 := RankCircuits.Cash.Proof.node q974 q37
                                          have q977 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q975 (@RankCircuits.Cash.Proof.aj ℝ q4 q390 q976)
                                          have q978 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                          have q979 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q978 (@RankCircuits.Cash.Proof.azl ℝ q4 q177)
                                          have q980 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q979 (@RankCircuits.Cash.Proof.aj ℝ q4 q177 q385)
                                          have q981 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q390 q976) (RankCircuits.Cash.Proof.node q177 q385)
                                          have q982 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q977 q980 q981
                                          have q984 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q180 q467 q18
                                          have q985 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨355918, 0, 17856⟩) (⟨0, 355918, 17856⟩) rfl
                                          have q986 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q361 q985 q18
                                          have q987 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q986 q939 q18
                                          have q988 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q7 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q989 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q988 (@RankCircuits.Cash.Proof.aj ℝ q4 q8 q12)
                                          have q990 := @RankCircuits.Cash.Proof.both ℝ _ q316 q317 q974 q37 RankCircuits.Cash.Proof.z q13 q13 q987 q989 (@RankCircuits.Cash.Proof.azl ℝ q4 q13)
                                          have q991 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q984 q990 (@RankCircuits.Cash.Proof.azl ℝ q4 q13)
                                          have q992 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q363 q83 q18
                                          have q993 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q991 q992 (@RankCircuits.Cash.Proof.azr ℝ q4 q13)
                                          have q996 := fun (q1 : ¬e.s ^ 498 + e.s ^ 2 ≤ tol / 4) => have q165 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q164 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                            have q170 := (fun (q110 : RankCircuits.Cash.L.D q117 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q118 q119 q121 q168 _ _ 1 _ (@RankCircuits.Cash.L.topD ℝ q4 q112) q128
                                            (RankCircuits.Cash.L.packD _ _ q165) q110 (@Eq.refl Bool true) :); have q171 := (@RankCircuits.Cash.L.unpackD ℝ q4 q117 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q170) :);
                                            have q172 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q109 q171 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q114 q116 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q114 _ _
                                            (@RankCircuits.Cash.Proof.aj ℝ _ _ q114) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q116) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                            have q310 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q172 q293 q309 :);
                                            have q327 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q72 q310 q326 :); have q591 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q171
                                            (RankCircuits.Cash.Proof.heqMul _ _ _ q585 q590) (@RankCircuits.Cash.Proof.both ℝ _ q114 q116 q588 q589 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q114 q588)
                                            (@RankCircuits.Cash.Proof.ajs ℝ _ q116 q589) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q625 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q591
                                            (RankCircuits.Cash.Proof.heqMul _ _ _ q608 q617) q624 :); have q636 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q575 q625 q635 :);
                                            have q749 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q636 q720 q748 :);
                                            have q777 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q558 q749 q776 :); have q964 := (fun (q478 : RankCircuits.Cash.L.D q480 1) =>
                                            have q908 := (@RankCircuits.Cash.L.unpackD ℝ q4 q480 RankCircuits.Cash.Proof.Kind.gt q478 :); have q914 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q907 q908 q913 :);
                                            have q915 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q897 q914 (@RankCircuits.Cash.Proof.both ℝ _ _ q893 _ q904 _ _ _
                                            (@RankCircuits.Cash.Proof.right1 ℝ _ q479 q910 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q910) (@RankCircuits.Cash.Proof.aj ℝ _ q479 _)) (@RankCircuits.Cash.Proof.right1 ℝ _ _ q903 q893 _ _
                                            (@RankCircuits.Cash.Proof.aj ℝ _ q893 q903) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                            have q937 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q856 q915 q936 :);
                                            have q960 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q777 q937 q959 :);
                                            have q963 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q39 q960 q962 :); (RankCircuits.Cash.Proof.hfalse q963 :) :); have q966 := (fun
                                            (q389 : RankCircuits.Cash.L.D q392 6) => RankCircuits.Cash.L.Triangle.conflict _ _ _ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q111 q57) q118 q393 q58 q394
                                            (@RankCircuits.Cash.Proof.both ℝ _ _ q391 _ q114 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q100 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q113 _ _
                                            (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q397 q399 q412 _ _ _ _ _ _ (RankCircuits.Cash.L.refute _ _ q477) (@RankCircuits.Cash.L.topD ℝ q4 q111)
                                            (@RankCircuits.Cash.L.topD ℝ q4 q57) (RankCircuits.Cash.L.refute _ _ q964) q389 (@RankCircuits.Cash.L.topD ℝ _ _) rfl :);
                                            have q967 := (@RankCircuits.Cash.L.unpackD ℝ q4 q392 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q966) :);
                                            have q968 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q388 q967 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q392 _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q390 q391 _ _ _
                                            (@RankCircuits.Cash.Proof.aj ℝ _ _ q391) (@RankCircuits.Cash.Proof.aj ℝ _ q390 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                            have q983 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q374 q968 q982 :);
                                            have q994 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q327 q983 q993 :);
                                            have q995 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q39 q994 q962 :); (RankCircuits.Cash.Proof.hfalse q995 :)
                                          exact Classical.byContradiction q996)
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     have q7 := fun (q1 : ¬e.s ^ 498 + tol / 2 + e.s ^ 2 ≤ 3 * tol / 4) => have q5 : ((3 * tol / 4) : ℝ) < (e.s ^ 498 + tol / 2 + e.s ^ 2) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination this + q5 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q7))
  unfold Cert.claim
  change _ ≤ (1 - 10^4 * e.s^2) * _
    * (∑ᶠ b : M.Key, ((M.cert h).B b).claim)
  have ht' : 10^4 * e.s^2 ≤ tol/4 := by (set_option backward.isDefEq.respectTransparency false in
                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                         have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                         let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                         let q6 := RankCircuits.Cash.Proof.pre e.s 1 RankCircuits.Cash.Proof.eps
                                         let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                         let q8 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q7) 1 RankCircuits.Cash.Proof.eps
                                         let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                         let q10 := RankCircuits.Cash.Proof.pre tol 1 RankCircuits.Cash.Proof.eps
                                         let q11 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                                         let q12 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q11) 1 RankCircuits.Cash.Proof.eps
                                         let q13 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                                         let q14 := RankCircuits.Cash.Proof.node q9 q13
                                         have q15 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q7
                                         have q16 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q11
                                         have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q18 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q17 (@RankCircuits.Cash.Proof.azr ℝ q5 q7)
                                         have q19 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
                                         have q20 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q19
                                         have q21 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 e.s) q20 (@RankCircuits.Cash.Proof.azr ℝ q5 q7)
                                         have q22 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q21 (And.left (And.right (Env.Valid.scales v)))
                                         have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q25 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q23 q24 q19
                                         have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q27 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 e.s) q26
                                         have q28 := @RankCircuits.Cash.Proof.ajs ℝ q5 q11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                                         have q29 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 tol) q27 q28
                                         have q30 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q29 ht
                                         have q31 := RankCircuits.Cash.L.negD _ _ 5 q25 (RankCircuits.Cash.L.packD _ _ q30)
                                         have q33 := fun (q4 : RankCircuits.Cash.L.D q14 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q15 q16 q18 (@RankCircuits.Cash.Proof.left1 ℝ _ q9 q13 _ _ q9
                                           (@RankCircuits.Cash.Proof.cLeaf ℝ _ q12 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q9)) 1 _ 6 _ (RankCircuits.Cash.L.packD _ _ q22) (@RankCircuits.Cash.L.topD ℝ q5 q11) q31 q4 rfl
                                         have q34 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q35 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q36 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q34 q35 q19
                                         have q37 := RankCircuits.Cash.L.negD _ _ _ q36 (RankCircuits.Cash.L.refute _ _ q33)
                                         let q38 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                         let q39 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                         have q40 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q38 q39) RankCircuits.Cash.Proof.Kind.ge q37
                                         have q41 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
                                         have q42 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                         have q43 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q44 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                                         have q45 := RankCircuits.Cash.L.log2Upper _ _ q42 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q43 q44)
                                         have q46 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
                                         have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q46 rfl
                                         have q48 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                         have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q48 rfl
                                         have q50 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q47 q49 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                         have q51 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q41 q50 (RankCircuits.Cash.L.packD _ _ q45)
                                         have q52 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                                           (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q51
                                         have q53 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨464821481065335343653, 0, 2083324999999⟩) rfl
                                         have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨464821481065335343653, 0, 2083324999999⟩) (⟨464821481065335343653, 0, 2083324999999⟩) q46 rfl
                                         have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨464821481065335343653, 0, 2083324999999⟩) (⟨0, 26823825459948, 83332⟩) q48 rfl
                                         have q56 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q54 q55 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                         have q57 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q52 q53 q56
                                         let q58 := RankCircuits.Cash.Proof.pre e.s 2 RankCircuits.Cash.Proof.eps
                                         let q59 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q58
                                         have q60 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q59
                                         have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 1 1 q46) rfl
                                         have q62 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q63 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         let q64 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q59) 1 RankCircuits.Cash.Proof.eps
                                         let q65 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q64
                                         have q66 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q63 (@RankCircuits.Cash.Proof.azr ℝ q5 q65)
                                         have q67 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q15 q60 q61 q62 q66
                                         have q68 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q67)
                                         have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q64) (@Eq.refl Bool true)
                                         have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q8) rfl
                                         let q71 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q64
                                         let q72 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q8
                                         have q73 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q69 q70 (@RankCircuits.Cash.Proof.aj ℝ q5 q71 q72)
                                         have q74 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q57 (RankCircuits.Cash.Proof.heqMul _ _ _ q68 q73) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q71 q72 _ _ _
                                           (@RankCircuits.Cash.Proof.aj ℝ _ _ q71) (@RankCircuits.Cash.Proof.aj ℝ _ _ q72) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                         have q75 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
                                         have q76 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                         have q77 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                         have q78 := RankCircuits.Cash.L.log2Lower _ _ q42 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q76 q77)
                                         have q79 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q80 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q76 q79 q19
                                         have q81 := RankCircuits.Cash.L.negD _ _ 1 q80 (RankCircuits.Cash.L.packD _ _ q78)
                                         have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q46 rfl
                                         have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q48 rfl
                                         have q84 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q82 q83 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                         have q85 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q75 q84 q81
                                         have q86 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q87 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                         have q88 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q86 q87 q19
                                         have q89 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                                           (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                                           (RankCircuits.Cash.L.negD _ _ _ q88 q85)
                                         have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨464821481065335343653, 0, 2083324999999⟩) (⟨0, 464821481065335343653, 2083324999999⟩) q46 rfl
                                         have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨464821481065335343653, 0, 2083324999999⟩) (⟨26823825846934, 0, 83332⟩) q48 rfl
                                         have q92 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q90 q91 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                         have q93 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q89 q53 q92
                                         let q95 := RankCircuits.Cash.Proof.leaf ⟨10000, 0, 0⟩ q58
                                         let q96 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q95) 1 RankCircuits.Cash.Proof.eps
                                         let q97 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q96
                                         let q98 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q65 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                           (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q97)) (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                           (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                         have q99 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨16, 0, 0⟩) rfl
                                         have q100 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨625, 0, 0⟩) rfl
                                         have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨625, 0, 0⟩) (⟨10000, 0, 0⟩) q46 rfl
                                         have q102 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl
                                         have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q46 rfl
                                         have q104 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                         have q105 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl
                                         have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q46 rfl
                                         have q107 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q108 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q42 q42 q105 q105 q106 q107
                                         have q109 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q108 q108 q102 q102 q103 q104
                                         have q110 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨25, 0, 0⟩) rfl
                                         have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨25, 0, 0⟩) (⟨625, 0, 0⟩) q46 rfl
                                         have q112 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                         have q113 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                         have q114 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨5, 0, 0⟩) rfl
                                         have q115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨25, 0, 0⟩) q46 rfl
                                         have q116 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q117 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q113 q113 q114 q114 q115 q116
                                         have q118 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q117 q117 q110 q110 q111 q112
                                         have q119 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                         have q120 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q109 q118 q99 q100 q101 q119
                                         have q121 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q95
                                         have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q58) rfl
                                         have q123 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                         have q124 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q125 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                         let q126 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q96
                                         have q127 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q125 (@RankCircuits.Cash.Proof.azl ℝ q5 q126)
                                         have q128 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q124 q127 (@RankCircuits.Cash.Proof.azl ℝ q5 q126)
                                         have q129 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q128 q123 (@RankCircuits.Cash.Proof.azr ℝ q5 q126)
                                         have q130 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q120 q60 q121 q122 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q65 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q65)
                                           (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) q129
                                         have q131 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨10000, 0, 0⟩) rfl
                                         have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q58) rfl
                                         have q135 := fun (q133 : RankCircuits.Cash.L.D q59 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q61 1 1 _ (RankCircuits.Cash.L.packD _ _ q22) (RankCircuits.Cash.L.packD _ _ q22) q133 rfl
                                         have q136 := @RankCircuits.Cash.L.weaken ℝ _ q59 1 3 rfl (RankCircuits.Cash.L.refute _ _ q135)
                                         have q137 := RankCircuits.Cash.L.posScaleD _ _ _ _ q131 q132 q136
                                         have q138 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                         have q139 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q140 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                         have q141 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q96 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q142 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q140 q141 q19
                                         have q143 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q139 q142 q19
                                         have q144 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q143 q138 q19
                                         have q146 := fun (q94 : RankCircuits.Cash.L.D q98 3) => RankCircuits.Cash.L.orClash _ _ _ _ q130 q137 (RankCircuits.Cash.L.negD _ _ _ q144 q94)
                                         have q147 := @RankCircuits.Cash.L.unpackD ℝ q5 q98 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q146)
                                         let q149 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast e.d) 2 RankCircuits.Cash.Proof.eps
                                         let q150 := RankCircuits.Cash.Proof.pre e.s 1 q149
                                         let q151 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q150
                                         let q152 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q151) 1 RankCircuits.Cash.Proof.eps
                                         let q153 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q152
                                         let q154 := RankCircuits.Cash.Proof.node q153 q38
                                         let q155 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q149
                                         let q156 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q155) 1 RankCircuits.Cash.Proof.eps
                                         let q157 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q156
                                         let q158 := RankCircuits.Cash.Proof.node q154 q157
                                         have q159 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q155
                                         have q160 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q151
                                         have q161 := RankCircuits.Cash.Proof.preR e.s _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q149)
                                         have q162 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q161 rfl
                                         let q163 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q156
                                         have q164 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q165 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q164 (@RankCircuits.Cash.Proof.azr ℝ q5 q153)
                                         have q166 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q156 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q167 := @RankCircuits.Cash.Proof.both ℝ _ q154 q157 q9 q163 q153 RankCircuits.Cash.Proof.z q153 q165 q166 (@RankCircuits.Cash.Proof.azr ℝ q5 q153)
                                         have q168 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q159 q15 q160 q162 (@RankCircuits.Cash.Proof.ajs ℝ q5 q163 q9) q167
                                         have q171 := RankCircuits.Cash.Proof.preB (Nat.cast e.d) _ _ _ 1 1 q46
                                         have q172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q171 rfl
                                         let q174 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast e.d) 1 RankCircuits.Cash.Proof.eps
                                         let q175 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q174
                                         have q176 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q175
                                         have q177 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1000, 0⟩) (⟨1000, 0, 0⟩) rfl
                                         have q178 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps) q175 (RankCircuits.Cash.Proof.leaf
                                           ⟨1000, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q175 q177 (@RankCircuits.Cash.Proof.azl ℝ q5 q175)
                                         have q179 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1000, 0, 0⟩) rfl
                                         have q180 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) q46 rfl
                                         have q181 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl
                                         have q182 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q179 q180 (RankCircuits.Cash.L.packD _ _ q181)
                                         have q183 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 999⟩) rfl
                                         have q184 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast e.d)
                                         have q185 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
                                         have q186 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 1000) q185
                                         have q187 := @RankCircuits.Cash.Proof.ajs ℝ q5 q175 (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps)
                                         have q188 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q184 q186 q187
                                         have q189 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q188 (And.left (Env.Valid.scales v))
                                         have q190 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q174 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q191 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q177 q190 q19
                                         have q192 := RankCircuits.Cash.L.negD _ _ 5 q191 (RankCircuits.Cash.L.packD _ _ q189)
                                         have q193 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) q46 rfl
                                         have q194 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q174) rfl
                                         have q195 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q193 q194 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                         have q196 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q183 q195 q192
                                         have q197 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q174 (⟨0, 1, 999⟩) (⟨1, 0, 999⟩) rfl
                                         have q198 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q86 q197 q19
                                         have q199 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) q46 rfl
                                         have q200 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q174) rfl
                                         have q201 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps) q175
                                         have q202 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q199 q200 q201
                                         have q203 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q179 q202 (RankCircuits.Cash.L.negD _ _ _ q198 q196)
                                         have q204 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl
                                         have q205 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) q48 rfl
                                         have q206 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                         have q207 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) q206 rfl
                                         let q208 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q175) 1 RankCircuits.Cash.Proof.eps
                                         have q209 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q208) (@Eq.refl Bool true)
                                         let q210 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q208
                                         have q211 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q210
                                         have q212 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q207 q209 q211
                                         have q213 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                           (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q210)
                                         have q214 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q205 q212 q213
                                         have q215 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q216 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q208 (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
                                         have q217 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q215 q216 q19
                                         have q218 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q79 q217 q19
                                         let q219 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                           (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 2⟩ q208))
                                         have q220 := RankCircuits.Cash.L.negD _ _ _ q218 (@RankCircuits.Cash.L.topD ℝ q5 q219)
                                         have q221 := RankCircuits.Cash.L.posScaleD _ _ _ 7 q204 q214 q220
                                         have q222 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨8, 0, 0⟩) rfl
                                         have q223 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨125, 0, 0⟩) rfl
                                         have q224 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨125, 0, 0⟩) (⟨1000, 0, 0⟩) q46 rfl
                                         have q225 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q46 rfl
                                         have q226 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                         have q227 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q108 q42 q102 q105 q225 q226
                                         have q228 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨5, 0, 0⟩) (⟨125, 0, 0⟩) q46 rfl
                                         have q229 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                         have q230 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q117 q113 q110 q114 q228 q229
                                         have q231 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                         have q232 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q227 q230 q222 q223 q224 q231
                                         have q233 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                         have q234 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                         have q235 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q210 (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                           (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q210 q234 (@RankCircuits.Cash.Proof.azl ℝ q5 q210)
                                         have q236 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q233 q235 (@RankCircuits.Cash.Proof.azl ℝ q5 q210)
                                         have q238 := fun (q173 : RankCircuits.Cash.L.D q175 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q176 q232 q178 q236 _ _ _ _ q173 q182 q203 q221 (@Eq.refl Bool true)
                                         have q240 := fun (q170 : RankCircuits.Cash.L.D q155 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q172 _ _ _ (RankCircuits.Cash.L.refute _ _ q238) (RankCircuits.Cash.L.refute _ _ q238) q170 rfl
                                         have q242 := fun (q169 : RankCircuits.Cash.L.D q151 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q162 _ 1 _ (RankCircuits.Cash.L.refute _ _ q240) (RankCircuits.Cash.L.packD _ _ q22) q169 rfl
                                         have q243 := @RankCircuits.Cash.L.weaken ℝ _ q151 1 3 rfl (RankCircuits.Cash.L.refute _ _ q242)
                                         have q245 := fun (q148 : RankCircuits.Cash.L.D q158 3) => RankCircuits.Cash.L.orClash _ _ _ _ q168 q243 q148
                                         have q246 := @RankCircuits.Cash.L.unpackD ℝ q5 q158 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q245)
                                         have q247 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q152 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q249 := @RankCircuits.Cash.L.linkOne ℝ q5 RankCircuits.Cash.L.Rules.realLaw
                                         have q250 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q251 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q250 (@RankCircuits.Cash.Proof.azl ℝ q5 q151)
                                         have q252 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                         have q253 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q184) q172
                                         have q254 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q253 (@RankCircuits.Cash.Proof.normAtom ℝ q5 e.s) q162
                                         have q255 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q150 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         let q256 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q150
                                         have q257 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Nat.cast e.d ^ 2 * e.s) q151 q256 q254 q255
                                         have q258 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q256
                                         have q259 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q257 q258
                                         have q260 := And.left (And.right (And.right (Env.Valid.scales v)))
                                         have q261 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q259 q260
                                         have q262 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q150 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q263 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q256 (RankCircuits.Cash.Proof.leaf
                                           ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q151 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q86 q262 q19
                                         have q264 := RankCircuits.Cash.L.negD _ _ 5 q263 (RankCircuits.Cash.L.packD _ _ q261)
                                         have q266 := fun (q248 : RankCircuits.Cash.L.D q153 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q160 q249 q251 (@RankCircuits.Cash.Proof.azr ℝ q5 q153) _ _ 6 _
                                           (RankCircuits.Cash.L.refute _ _ q242) q252 q264 q248 rfl
                                         have q267 := RankCircuits.Cash.L.negD _ _ _ q247 (RankCircuits.Cash.L.refute _ _ q266)
                                         have q268 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q152) RankCircuits.Cash.Proof.Kind.ge q267
                                         have q269 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q246 q268 (@RankCircuits.Cash.Proof.left0 ℝ _ q154 q157 _ q38 _ (@RankCircuits.Cash.Proof.left0 ℝ _ q153 q38 _ _ q38 q247
                                           (@RankCircuits.Cash.Proof.azl ℝ _ q38)) (@RankCircuits.Cash.Proof.aj ℝ _ q38 q157))
                                         let q271 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 3⟩ q10)) 1 RankCircuits.Cash.Proof.eps
                                         let q272 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q12)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q271)
                                         have q273 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 3⟩ q10)
                                         have q274 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q10) rfl
                                         have q275 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 3⟩) rfl
                                         have q276 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
                                         have q277 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q278 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q249 q108 q275 q102 q276 q277
                                         have q279 := @RankCircuits.Cash.Proof.ajs ℝ q5 q39 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                         have q280 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                         have q281 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q280 q35 q19
                                         let q282 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q271
                                         have q283 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q281 (@RankCircuits.Cash.Proof.azl ℝ q5 q282)
                                         have q284 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q16 q278 q273 q274 q279 q283
                                         have q286 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q35 (@RankCircuits.Cash.Proof.azr ℝ q5 q9)
                                         have q288 := fun (q285 : RankCircuits.Cash.L.D q11 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q15 q16 q18 q286 1 _ 6 _ (RankCircuits.Cash.L.packD _ _ q22) q285 q31
                                           (@RankCircuits.Cash.L.topD ℝ q5 q14) rfl
                                         have q289 := @RankCircuits.Cash.L.weaken ℝ _ q11 1 3 rfl (RankCircuits.Cash.L.refute _ _ q288)
                                         have q290 := RankCircuits.Cash.L.posScaleD _ _ _ _ q275 q274 q289
                                         have q291 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q271) rfl
                                         have q292 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q48 rfl
                                         have q293 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q12) rfl
                                         have q294 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q292 q293 (@RankCircuits.Cash.Proof.aj ℝ _ _ q13)
                                         have q295 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q13) q282
                                         have q296 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q294 q291 q295
                                         have q299 := fun (q270 : RankCircuits.Cash.L.D q272 3) => have q297 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q105 q296 q270 :); (RankCircuits.Cash.L.orClash _ _ _ _ q284 q290 q297 :)
                                         have q300 := @RankCircuits.Cash.L.unpackD ℝ q5 q272 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q299)
                                         have q301 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q269 (RankCircuits.Cash.Proof.heqMul _ _ _ q300 q296) (@RankCircuits.Cash.Proof.both ℝ _ q38 q157 _ q282 _ _ _
                                           (@RankCircuits.Cash.Proof.right1 ℝ _ _ q13 q38 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q38 q13) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q157 q282)
                                           (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                         have q302 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                         let q303 := RankCircuits.Cash.Proof.node q38 q13
                                         let q304 := RankCircuits.Cash.Proof.node q97 q303
                                         have q305 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q304
                                         have q306 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q302 (@RankCircuits.Cash.Proof.aj ℝ q5 q97 q303) q305
                                         let q307 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q304
                                         have q308 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q306 (@RankCircuits.Cash.Proof.aj ℝ q5 q65 q307)
                                         let q309 := RankCircuits.Cash.Proof.node q157 q282
                                         have q310 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q309
                                         let q311 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q309
                                         have q312 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q65 q307) q311
                                         have q313 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q308 q310 q312
                                         have q314 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q147 q301 q313
                                         have q315 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 464821481065335343653, 2083324999999⟩ RankCircuits.Cash.Proof.eps) q65
                                         have q316 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨26823825846934, 0, 83332⟩) (⟨6, 0, 0⟩) (⟨26823826346932, 0, 83332⟩) rfl
                                         have q317 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨26823826346932, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q304
                                         have q318 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q316 q317
                                         let q319 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 464821481065335343653, 2083324999999⟩ RankCircuits.Cash.Proof.eps) q65
                                         let q320 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨26823826346932, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q304
                                         have q321 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q315 q318 (@RankCircuits.Cash.Proof.aj ℝ q5 q319 q320)
                                         let q322 := RankCircuits.Cash.Proof.node q319 q320
                                         have q323 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q321 (@RankCircuits.Cash.Proof.aj ℝ q5 q322 q311)
                                         have q324 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q93 q314 q323
                                         have q325 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 26823825459948, 83332⟩) (⟨26823826346932, 0, 83332⟩) (⟨886984, 0, 83332⟩) rfl
                                         have q326 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q8 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q327 := @RankCircuits.Cash.Proof.right0 ℝ _ q38 q13 q72 q9 q14 q326 (@RankCircuits.Cash.Proof.aj ℝ q5 q9 q13)
                                         let q328 := RankCircuits.Cash.Proof.node q97 q14
                                         have q329 := @RankCircuits.Cash.Proof.right1 ℝ _ q97 q303 q72 q14 q328 q327 (@RankCircuits.Cash.Proof.aj ℝ q5 q97 q14)
                                         have q330 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨886984, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q328
                                         have q331 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q325 q329 q330
                                         have q332 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨464821481065335343653, 0, 2083324999999⟩) (⟨0, 464821481065335343653, 2083324999999⟩) rfl
                                         have q333 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q332 q124 q19
                                         let q334 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨886984, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q328
                                         have q335 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q333 q331 (@RankCircuits.Cash.Proof.azl ℝ q5 q334)
                                         have q336 := @RankCircuits.Cash.Proof.right0 ℝ _ q322 q311 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                           ⟨464821481065335343653, 0, 2083324999999⟩ RankCircuits.Cash.Proof.eps) q71) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 26823825459948, 83332⟩ (RankCircuits.Cash.Proof.pre
                                           (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q72)) q334 (RankCircuits.Cash.Proof.node q334 q311) q335
                                           (@RankCircuits.Cash.Proof.aj ℝ q5 q334 q311)
                                         have q337 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q74 q324 q336
                                         have q338 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 193492⟩) rfl
                                         have q339 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                         have q340 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193493, 0, 0⟩) q339 rfl
                                         have q341 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                         have q342 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q341 rfl
                                         have q343 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 193493, 0⟩) (⟨193493, 0, 0⟩) rfl
                                         have q344 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨83333, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                         have q345 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q343 q344
                                         have q346 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q42 q113 q105 q114 q340 q342 q345 (@Eq.refl Bool true)
                                         have q347 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨83333, 0, 0⟩) (⟨0, 83333, 0⟩) rfl
                                         have q348 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q343 q347 q19
                                         have q349 := RankCircuits.Cash.L.negD _ _ 1 q348 (RankCircuits.Cash.L.packD _ _ q346)
                                         have q350 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 193492⟩) (⟨1, 0, 0⟩) q48 rfl
                                         have q351 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 83333, 0⟩) (⟨1, 0, 193492⟩) (⟨0, 83333, 193492⟩) q206 rfl
                                         have q352 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q350 q351 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                         have q353 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q338 q352 q349
                                         have q354 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 83333, 193492⟩) (⟨83333, 0, 193492⟩) rfl
                                         have q355 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q79 q354 q19
                                         have q356 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨83333, 0, 193492⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                           (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q355 q353)
                                         have q357 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨386986, 0, 83332⟩) rfl
                                         have q358 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨386986, 0, 83332⟩) (⟨0, 386986, 83332⟩) q48 rfl
                                         have q359 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 193492⟩) (⟨386986, 0, 83332⟩) (⟨2, 0, 0⟩) q206 rfl
                                         have q360 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q358 q359 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                         have q361 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q356 q357 q360
                                         have q364 := fun (q362 : RankCircuits.Cash.L.D q219 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q176 q232 q178 q236 _ _ _ _ (@RankCircuits.Cash.L.topD ℝ q5 q175) q182 q203
                                           (@RankCircuits.Cash.L.posScaleD ℝ _ _ _ _ 2 q204 q214 (@RankCircuits.Cash.L.negD ℝ _ q219 _ 1 q218 q362)) rfl
                                         have q365 := RankCircuits.Cash.L.negD _ _ _ q218 (RankCircuits.Cash.L.refute _ _ q364)
                                         have q366 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                           (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 2⟩ q208))) RankCircuits.Cash.Proof.Kind.ge q365
                                         have q367 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨6, 0, 0⟩) rfl
                                         have q368 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) q48 rfl
                                         have q369 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) q206 rfl
                                         have q370 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨6, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q208) rfl
                                         have q371 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q369 q370 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                         let q372 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q208
                                         have q373 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                           (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q372)
                                         have q374 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q368 q371 q373
                                         have q375 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q366 q367 q374
                                         have q376 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl
                                         have q377 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q208 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q378 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q208 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q379 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q208) q163 q372 RankCircuits.Cash.Proof.z q163 q378 (@RankCircuits.Cash.Proof.azl ℝ q5 q163)
                                         have q380 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q176 q159 q172 q377 q379
                                         have q381 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q156 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q382 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q378 q381 q19
                                         have q383 := RankCircuits.Cash.L.negD _ _ 4 q382 (RankCircuits.Cash.L.packD _ _ q380)
                                         have q384 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q208) rfl
                                         have q385 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q156) rfl
                                         have q386 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q384 q385 (@RankCircuits.Cash.Proof.aj ℝ _ q210 _)
                                         have q387 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q376 q386 q383
                                         have q388 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q210 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q156)) RankCircuits.Cash.Proof.Kind.eq q387
                                         have q389 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q208) rfl
                                         have q390 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q156) rfl
                                         have q391 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q389 q390 (@RankCircuits.Cash.Proof.aj ℝ _ _ q163)
                                         have q392 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q208 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                         have q393 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q392 (@RankCircuits.Cash.Proof.azl ℝ q5 q163)
                                         have q394 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q163
                                         have q395 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q393 q394
                                         have q396 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                           (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q163)
                                         have q397 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q395 q396
                                         have q398 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q375 (RankCircuits.Cash.Proof.heqMul _ _ _ q388 q391) q397
                                         let q400 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q271
                                         let q401 := RankCircuits.Cash.Proof.node q126 q400
                                         have q402 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q10 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
                                         have q403 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q402 (@RankCircuits.Cash.Proof.azr ℝ q5 q95)
                                         have q404 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q271 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q405 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q404 (@RankCircuits.Cash.Proof.azr ℝ q5 q126)
                                         have q406 := RankCircuits.Cash.L.posScaleD _ _ _ _ q131 q132 (@RankCircuits.Cash.L.topD ℝ q5 q59)
                                         have q407 := RankCircuits.Cash.L.posScaleD _ _ _ _ q275 q274 (RankCircuits.Cash.L.refute _ _ q288)
                                         have q408 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 9999⟩) rfl
                                         have q409 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 10)
                                         have q410 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q46 rfl
                                         have q411 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q409 q410
                                         have q412 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) q46 rfl
                                         have q413 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q411 q412
                                         have q414 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 e.s)
                                         have q415 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q414 q61
                                         have q416 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q413 q415 q122
                                         have q417 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) q46 rfl
                                         have q418 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 4) q417
                                         have q419 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 tol) q418 q274
                                         have q420 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 tol 4) q419
                                         have q421 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q10 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
                                         have q422 := @RankCircuits.Cash.Proof.aj ℝ q5 q95 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 3⟩ q10)
                                         have q423 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q416 (RankCircuits.Cash.Proof.normNeg _ _ _ q420 q421) q422
                                         have q425 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q58) rfl
                                         have q426 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨1, 0, 9999⟩) (⟨0, 1, 39999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q10) rfl
                                         have q427 := @RankCircuits.Cash.Proof.aj ℝ q5 q59 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 39999⟩ q10)
                                         have q428 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q425 q426 q427
                                         have q430 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 39999⟩) (⟨10000, 0, 0⟩) (⟨0, 1, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q10) rfl
                                         have q431 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q132 q430 q422
                                         have q437 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 386986, 83332⟩) (⟨0, 6, 0⟩) (⟨0, 886984, 83332⟩) rfl
                                         have q438 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 886984, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q126
                                         have q439 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q437 q438
                                         have q440 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 6, 0⟩) (⟨0, 4, 0⟩) rfl
                                         let q441 := RankCircuits.Cash.Proof.node q163 q400
                                         have q442 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q441
                                         have q443 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q440 q442
                                         have q444 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 886984, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                           (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q126) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩
                                           (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q441)
                                         have q445 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q439 q443 q444
                                         have q447 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨886984, 0, 83332⟩) (⟨0, 886984, 83332⟩) rfl
                                         have q448 := @RankCircuits.Cash.Proof.left0 ℝ _ q97 q14 q126 RankCircuits.Cash.Proof.z q14 q141 (@RankCircuits.Cash.Proof.azl ℝ q5 q14)
                                         have q449 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨886984, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q328 (RankCircuits.Cash.Proof.leaf ⟨0, 886984, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                           (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q126 RankCircuits.Cash.Proof.z q14 q14 q447 q448 (@RankCircuits.Cash.Proof.azl ℝ q5 q14)
                                         have q450 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q271 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q451 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q166 q450 q19
                                         have q452 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                           ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q309 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                           (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q441 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q138 q451 q19
                                         have q453 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q449 q452 (@RankCircuits.Cash.Proof.azr ℝ q5 q14)
                                         have q455 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q456 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q164 q455 q19
                                         have q458 := fun (q1 : ¬10 ^ 4 * e.s ^ 2 ≤ tol / 4) => have q424 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q423 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                           have q429 := (RankCircuits.Cash.L.posScaleD _ _ _ 1 q408 q428 (RankCircuits.Cash.L.packD _ _ q424) :); have q432 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q131 q431 q429 :); have q434 := (fun
                                           (q399 : RankCircuits.Cash.L.D q401 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q121 q273 q403 q405 _ _ _ _ q406 q407 q432 q399 (@Eq.refl Bool true) :);
                                           have q435 := (@RankCircuits.Cash.L.unpackD ℝ q5 q401 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q434) :);
                                           have q436 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q398 q435 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q126 q400 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q126)
                                           (@RankCircuits.Cash.Proof.left1 ℝ _ _ q163 q400 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q163 q400) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                           have q446 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q361 q436 q445 :);
                                           have q454 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q337 q446 q453 :);
                                           have q457 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q40 q454 q456 :); (RankCircuits.Cash.Proof.hfalse q457 :)
                                         exact Classical.byContradiction q458)
  have hs : 10^4 * e.s^2 ≤ 1 := by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                    let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                    let q5 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast e.d) 2 RankCircuits.Cash.Proof.eps
                                    let q6 := RankCircuits.Cash.Proof.pre e.s 1 q5
                                    let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                    let q8 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q7) 1 RankCircuits.Cash.Proof.eps
                                    let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                    have q10 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q7
                                    have q11 := @RankCircuits.Cash.L.linkOne ℝ q4 RankCircuits.Cash.L.Rules.realLaw
                                    have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q13 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q12 (@RankCircuits.Cash.Proof.azl ℝ q4 q7)
                                    have q15 := RankCircuits.Cash.Proof.preR e.s _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q5)
                                    have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                                    let q18 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                                    have q19 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                    have q20 := RankCircuits.Cash.Proof.preB (Nat.cast e.d) _ _ _ 1 1 q19
                                    have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
                                    let q23 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast e.d) 1 RankCircuits.Cash.Proof.eps
                                    let q24 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q23
                                    have q25 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q24
                                    have q26 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨8, 0, 0⟩) rfl
                                    have q27 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨125, 0, 0⟩) rfl
                                    have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨125, 0, 0⟩) (⟨1000, 0, 0⟩) q19 rfl
                                    have q29 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                    have q30 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl
                                    have q31 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl
                                    have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q19 rfl
                                    have q33 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                    have q34 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) (@RankCircuits.Cash.L.linkAtom ℝ _ _ _)
                                      (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q19 rfl)
                                      (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q29 q30 q31 q32 q33
                                    have q35 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                    have q36 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨25, 0, 0⟩) rfl
                                    have q37 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl
                                    have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨5, 0, 0⟩) (⟨125, 0, 0⟩) q19 rfl
                                    have q39 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                    have q40 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) (@RankCircuits.Cash.L.linkAtom ℝ _ _ _)
                                      (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q19 rfl)
                                      (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q35 q36 q37 q38 q39
                                    have q41 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    have q42 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q34 q40 q26 q27 q28 q41
                                    have q43 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1000, 0⟩) (⟨1000, 0, 0⟩) rfl
                                    have q44 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps) q24 (RankCircuits.Cash.Proof.leaf
                                      ⟨1000, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q24 q43 (@RankCircuits.Cash.Proof.azl ℝ q4 q24)
                                    have q45 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1000, 0, 0⟩) rfl
                                    have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) q19 rfl
                                    have q47 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl
                                    have q48 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q45 q46 (RankCircuits.Cash.L.packD _ _ q47)
                                    have q49 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999⟩) rfl
                                    have q50 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast e.d)
                                    have q51 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
                                    have q52 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 1000) q51
                                    have q53 := @RankCircuits.Cash.Proof.ajs ℝ q4 q24 (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps)
                                    have q54 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q50 q52 q53
                                    have q55 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q54 (And.left (Env.Valid.scales v))
                                    have q56 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q57 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                    have q58 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q43 q56 q57
                                    have q59 := RankCircuits.Cash.L.negD _ _ 5 q58 (RankCircuits.Cash.L.packD _ _ q55)
                                    have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) q19 rfl
                                    have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q23) rfl
                                    have q62 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q60 q61 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q63 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q49 q62 q59
                                    have q64 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q65 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q23 (⟨0, 1, 999⟩) (⟨1, 0, 999⟩) rfl
                                    have q66 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q64 q65 q57
                                    have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) q19 rfl
                                    have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q23) rfl
                                    have q69 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps) q24
                                    have q70 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q67 q68 q69
                                    have q71 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q45 q70 (RankCircuits.Cash.L.negD _ _ _ q66 q63)
                                    have q72 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨3, 0, 0⟩) rfl
                                    have q73 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                    have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) q73 rfl
                                    have q75 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                    have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) q75 rfl
                                    let q77 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q24) 1 RankCircuits.Cash.Proof.eps
                                    have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q77) (@Eq.refl Bool true)
                                    let q79 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q77
                                    have q80 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q79
                                    have q81 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q76 q78 q80
                                    have q82 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q79) (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    have q83 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q81 q74 q82
                                    have q84 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q85 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q86 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q77 (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
                                    have q87 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q85 q86 q57
                                    have q88 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q87 q84 q57
                                    let q89 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 2⟩ q77)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                      (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    have q90 := RankCircuits.Cash.L.negD _ _ _ q88 (@RankCircuits.Cash.L.topD ℝ q4 q89)
                                    have q91 := RankCircuits.Cash.L.posScaleD _ _ _ 7 q72 q83 q90
                                    have q93 := fun (q22 : RankCircuits.Cash.L.D q24 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q25 q42 q44 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                      (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                      (@RankCircuits.Cash.Proof.azr ℝ _ _)) _ _ _ _ q22 q48 q71 q91 rfl
                                    have q95 := fun (q17 : RankCircuits.Cash.L.D q18 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q21 _ _ _ (RankCircuits.Cash.L.refute _ _ q93) (RankCircuits.Cash.L.refute _ _ q93) q17 rfl
                                    have q96 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q57
                                    let q97 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 1 RankCircuits.Cash.Proof.eps)
                                    have q98 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 e.s) q96 (@RankCircuits.Cash.Proof.azr ℝ q4 q97)
                                    have q99 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q98 (And.left (And.right (Env.Valid.scales v)))
                                    have q101 := fun (q14 : RankCircuits.Cash.L.D q7 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q16 _ 1 _ (RankCircuits.Cash.L.refute _ _ q95) (RankCircuits.Cash.L.packD _ _ q99) q14 rfl
                                    have q102 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                    have q103 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q50) q21
                                    have q104 := @RankCircuits.Cash.Proof.normMul ℝ _ (Nat.cast e.d ^ 2) e.s q18 q97 q7 q103 (@RankCircuits.Cash.Proof.normAtom ℝ q4 e.s) q16
                                    have q105 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q106 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Nat.cast e.d ^ 2 * e.s) q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6) q104 q105
                                    have q107 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q106 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q108 := And.left (And.right (And.right (Env.Valid.scales v)))
                                    have q109 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q107 q108
                                    have q110 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q111 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6) (RankCircuits.Cash.Proof.leaf
                                      ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q7 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q64 q110 q57
                                    have q112 := RankCircuits.Cash.L.negD _ _ 5 q111 (RankCircuits.Cash.L.packD _ _ q109)
                                    have q114 := fun (q3 : RankCircuits.Cash.L.D q9 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q10 q11 q13 (@RankCircuits.Cash.Proof.azr ℝ q4 q9) _ _ 6 _
                                      (RankCircuits.Cash.L.refute _ _ q101) q102 q112 q3 rfl
                                    have q115 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q116 := RankCircuits.Cash.L.negD _ _ _ q115 (RankCircuits.Cash.L.refute _ _ q114)
                                    let q117 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                    have q118 := @RankCircuits.Cash.L.unpackD ℝ q4 q117 RankCircuits.Cash.Proof.Kind.ge q116
                                    have q119 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                                    have q120 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q121 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                                    have q122 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q120 q121
                                    have q123 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ q29 q122)
                                    have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q19 rfl
                                    have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q73 rfl
                                    have q126 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q124 q125 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q127 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q119 q126 q123
                                    have q128 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                                      (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q127
                                    have q129 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨332504719337114318973, 0, 520831249999⟩) rfl
                                    have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨332504719337114318973, 0, 520831249999⟩) (⟨332504719337114318973, 0, 520831249999⟩) q19 rfl
                                    have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨332504719337114318973, 0, 520831249999⟩) (⟨0, 76752464500272, 83332⟩) q73 rfl
                                    have q132 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q130 q131 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q133 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q128 q129 q132
                                    have q134 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q18
                                    have q135 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q77 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q136 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q77 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let q137 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q18) 1 RankCircuits.Cash.Proof.eps
                                    let q138 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q137
                                    have q139 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q136 (@RankCircuits.Cash.Proof.azr ℝ q4 q138)
                                    have q140 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q25 q134 q21 q135 q139
                                    have q141 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q140)
                                    have q142 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q133 q141 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q138 _ _ _ _
                                      (@RankCircuits.Cash.Proof.aj ℝ _ _ q138) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                    have q143 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 83332⟩) rfl
                                    have q144 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                    have q145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193493, 0, 0⟩) q144 rfl
                                    have q146 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                    have q147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q146 rfl
                                    have q148 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨0, 193493, 0⟩) (⟨193493, 0, 0⟩) rfl
                                    have q149 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨83333, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    have q150 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q148 q149
                                    have q151 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q29 q35 q31 q37 q145 q147 q150 (@Eq.refl Bool true)
                                    have q152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 83332⟩) (⟨1, 0, 0⟩) q75 rfl
                                    have q153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 193493, 0⟩) (⟨1, 0, 83332⟩) (⟨0, 193493, 83332⟩) q73 rfl
                                    have q154 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q152 q153 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q155 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q143 q154 (RankCircuits.Cash.L.packD _ _ q151)
                                    have q156 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 193493, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                      (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q155
                                    have q157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q75 rfl
                                    have q158 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 193493, 83332⟩) (⟨4, 0, 0⟩) (⟨0, 773972, 83332⟩) q73 rfl
                                    have q159 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q157 q158 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q160 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q156 q30 q159
                                    let q162 := RankCircuits.Cash.Proof.pre e.s 2 RankCircuits.Cash.Proof.eps
                                    let q163 := RankCircuits.Cash.Proof.leaf ⟨10000, 0, 0⟩ q162
                                    let q164 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q163) 1 RankCircuits.Cash.Proof.eps
                                    let q165 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q164
                                    have q166 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q163
                                    have q167 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q12 (@RankCircuits.Cash.Proof.azl ℝ q4 q163)
                                    have q168 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨10000, 0, 0⟩) rfl
                                    have q169 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q162) rfl
                                    let q170 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q162
                                    have q171 := RankCircuits.Cash.L.posScaleD _ _ _ _ q168 q169 (@RankCircuits.Cash.L.topD ℝ q4 q170)
                                    have q172 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q162 (⟨0, 10000, 0⟩) (⟨10000, 0, 0⟩) rfl
                                    have q173 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q64 q172 q57
                                    have q174 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q162 (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) rfl
                                    have q175 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q12 q174 q57
                                    have q176 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 10)
                                    have q177 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q19 rfl
                                    have q178 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q176 q177
                                    have q179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) q19 rfl
                                    have q180 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q178 q179
                                    have q181 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 e.s)
                                    have q182 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 1 1 q19) rfl
                                    have q183 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q181 q182
                                    have q184 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q162) rfl
                                    have q185 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q180 q183 q184
                                    have q186 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q64
                                    have q187 := @RankCircuits.Cash.Proof.ajs ℝ q4 q163 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                    have q188 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q185 q186 q187
                                    have q194 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl
                                    have q195 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q164) rfl
                                    have q198 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                    have q199 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                    have q200 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q79 (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q79 q199 (@RankCircuits.Cash.Proof.azl ℝ q4 q79)
                                    have q201 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q200 q198 (@RankCircuits.Cash.Proof.azr ℝ q4 q79)
                                    have q204 := fun (q197 : RankCircuits.Cash.L.D q89 1) => have q202 := (RankCircuits.Cash.L.posScaleD _ _ _ 2 q72 q83 (@RankCircuits.Cash.L.negD ℝ _ q89 _ 1 q88 q197) :);
                                      (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q25 q42 q44 q201 _ _ _ _ (@RankCircuits.Cash.L.topD ℝ q4 q24) q48 q71 q202 (@Eq.refl Bool true) :)
                                    have q205 := RankCircuits.Cash.L.negD _ _ _ q88 (RankCircuits.Cash.L.refute _ _ q204)
                                    have q206 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                      (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 2⟩ q77)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                      (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.ge q205
                                    have q207 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨6, 0, 0⟩) rfl
                                    have q208 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) q73 rfl
                                    have q209 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) q75 rfl
                                    have q210 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨6, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q77) rfl
                                    have q211 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q209 q210 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    let q212 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q77
                                    have q213 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q212) (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    have q214 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q211 q208 q213
                                    have q215 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q206 q207 q214
                                    let q217 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q170) 1 RankCircuits.Cash.Proof.eps
                                    let q218 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 3⟩ q217)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                      (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 3⟩ q164))
                                    have q219 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨16, 0, 0⟩) rfl
                                    have q220 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨625, 0, 0⟩) rfl
                                    have q221 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨625, 0, 0⟩) (⟨10000, 0, 0⟩) q19 rfl
                                    have q222 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q19 rfl
                                    have q223 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                    have q224 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q19 rfl
                                    have q225 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q226 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q29 q29 q31 q31 q224 q225
                                    have q227 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q226 q226 q30 q30 q222 q223
                                    have q228 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨25, 0, 0⟩) (⟨625, 0, 0⟩) q19 rfl
                                    have q229 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                    have q230 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨25, 0, 0⟩) q19 rfl
                                    have q231 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q232 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q35 q35 q37 q37 q230 q231
                                    have q233 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q232 q232 q36 q36 q228 q229
                                    have q234 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    have q235 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q227 q233 q219 q220 q221 q234
                                    have q236 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q170
                                    let q237 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q217
                                    have q238 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q237
                                    have q239 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q237) (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    have q240 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q238 q239
                                    have q241 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                    have q242 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q217 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    let q243 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q217
                                    have q244 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q243 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q237 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q241 q242 q57
                                    have q245 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                    have q246 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q245 (@RankCircuits.Cash.Proof.azl ℝ q4 q165)
                                    have q247 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q244 q246 (@RankCircuits.Cash.Proof.azl ℝ q4 q165)
                                    have q248 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q235 q236 q166 q184 q240 q247
                                    have q251 := fun (q249 : RankCircuits.Cash.L.D q170 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q182 1 1 _ (RankCircuits.Cash.L.packD _ _ q99) (RankCircuits.Cash.L.packD _ _ q99) q249 rfl
                                    have q252 := @RankCircuits.Cash.L.weaken ℝ _ q170 1 3 rfl (RankCircuits.Cash.L.refute _ _ q251)
                                    have q253 := RankCircuits.Cash.L.posScaleD _ _ _ _ q168 q169 q252
                                    have q254 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) q75 rfl
                                    have q255 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q217) (@Eq.refl Bool true)
                                    have q256 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q243
                                    have q257 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q254 q255 q256
                                    have q258 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) q73 rfl
                                    have q259 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q164) rfl
                                    have q260 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q258 q259 (@RankCircuits.Cash.Proof.aj ℝ _ _ q165)
                                    have q261 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q243) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                      (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q165)
                                    have q262 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q257 q260 q261
                                    have q263 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q217 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
                                    have q264 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 3⟩ q217) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                                      (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                                      ⟨0, 1, 3⟩ q217) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q85 q263 q57
                                    have q265 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q164 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
                                    have q266 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q84 q265 q57
                                    have q267 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q264 q266 q57
                                    have q270 := fun (q216 : RankCircuits.Cash.L.D q218 3) => have q268 := (RankCircuits.Cash.L.posScaleD _ _ _ 3 q30 q262 (RankCircuits.Cash.L.negD _ _ _ q267 q216) :);
                                      (RankCircuits.Cash.L.orClash _ _ _ _ q248 q253 q268 :)
                                    have q271 := @RankCircuits.Cash.L.unpackD ℝ q4 q218 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q270)
                                    have q272 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q75 rfl
                                    have q273 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q217) rfl
                                    let q274 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q217
                                    have q275 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q274
                                    have q276 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q272 q273 q275
                                    have q277 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q73 rfl
                                    have q278 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨2, 0, 0⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q164) rfl
                                    have q279 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q277 q278 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    let q280 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q164
                                    have q281 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q274) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                      (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q280)
                                    have q282 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q276 q279 q281
                                    have q283 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨0, 6, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                    let q284 := RankCircuits.Cash.Proof.node q212 q274
                                    have q285 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q284
                                    have q286 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q283 (@RankCircuits.Cash.Proof.aj ℝ q4 q212 q274) q285
                                    have q287 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨0, 6, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                    have q288 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q280
                                    have q289 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q287 q288
                                    have q290 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q284) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                      (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q280)
                                    have q291 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q286 q289 q290
                                    have q292 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q215 (RankCircuits.Cash.Proof.heqMul _ _ _ q271 q282) q291
                                    have q294 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨0, 773972, 83332⟩) (⟨0, 4, 0⟩) (⟨0, 1107304, 83332⟩) rfl
                                    have q295 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                    have q296 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q284 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q284 q295 (@RankCircuits.Cash.Proof.azl ℝ q4 q284)
                                    have q297 := @RankCircuits.Cash.Proof.aj ℝ q4 q284 (RankCircuits.Cash.Proof.leaf ⟨0, 1107304, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    have q298 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q296 q294 q297
                                    have q300 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨0, 76752464500272, 83332⟩) (⟨0, 1107304, 83332⟩) (⟨0, 76752465607576, 83332⟩) rfl
                                    have q301 := @RankCircuits.Cash.Proof.right0 ℝ _ q212 q274 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q77) RankCircuits.Cash.Proof.z q274 q136 (@RankCircuits.Cash.Proof.azl ℝ q4 q274)
                                    let q302 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨332504719337114318973, 0, 520831249999⟩ RankCircuits.Cash.Proof.eps) q138
                                    have q303 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q301 (@RankCircuits.Cash.Proof.aj ℝ q4 q302 q274)
                                    have q304 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q302 q274) (RankCircuits.Cash.Proof.leaf ⟨0, 76752465607576, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                      (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    have q305 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q303 q300 q304
                                    have q307 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q97
                                    let q308 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q97) 1 RankCircuits.Cash.Proof.eps
                                    have q309 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q308 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q310 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q308 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q311 := @RankCircuits.Cash.Proof.left1 ℝ _ q237 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q308) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q308) RankCircuits.Cash.Proof.z q237 q310
                                      (@RankCircuits.Cash.Proof.azr ℝ q4 q237)
                                    have q312 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q307 q236 q182 q309 q311
                                    have q313 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q312)
                                    have q314 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q217) rfl
                                    have q315 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q308) (@Eq.refl Bool true)
                                    let q316 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q308
                                    have q317 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q217) q316
                                    have q318 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q314 q315 q317
                                    have q319 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                                    have q320 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                    have q321 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    have q322 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q320 q321
                                    have q323 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q29 q322)
                                    have q324 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q320 q84 q57
                                    have q325 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q19 rfl
                                    have q326 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q73 rfl
                                    have q327 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q325 q326 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q328 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q319 q327 (RankCircuits.Cash.L.negD _ _ 1 q324 q323)
                                    have q329 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                    have q330 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q64 q329 q57
                                    have q331 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                                      (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                                      (RankCircuits.Cash.L.negD _ _ _ q330 q328)
                                    have q332 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨332504719337114318973, 0, 520831249999⟩) (⟨0, 332504719337114318973, 520831249999⟩) q19 rfl
                                    have q333 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨332504719337114318973, 0, 520831249999⟩) (⟨76752465607576, 0, 83332⟩) q73 rfl
                                    have q334 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q332 q333 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q335 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q331 q129 q334
                                    have q336 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q313 q318) q335 (@RankCircuits.Cash.Proof.both ℝ _ _ q316 _ _ _ _ _
                                      (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ q316 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                    let q338 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q138 q117) q316
                                    have q339 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q308 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q340 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q137 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    let q341 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q137
                                    have q342 := @RankCircuits.Cash.Proof.left0 ℝ _ q341 q9 q138 RankCircuits.Cash.Proof.z q9 q340 (@RankCircuits.Cash.Proof.azl ℝ q4 q9)
                                    have q343 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q342 q339 (@RankCircuits.Cash.Proof.azr ℝ q4 q9)
                                    have q344 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q134 q307 q10 q16 (@RankCircuits.Cash.Proof.aj ℝ q4 q138 q316) q343
                                    have q345 := @RankCircuits.Cash.L.weaken ℝ _ q7 1 3 rfl (RankCircuits.Cash.L.refute _ _ q101)
                                    have q346 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q137 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q347 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q348 := @RankCircuits.Cash.Proof.both ℝ _ q138 q117 q341 q9 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q346 q347 q57
                                    have q349 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q308 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q350 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q138 q117) q316 (RankCircuits.Cash.Proof.node q341 q9) (RankCircuits.Cash.Proof.leaf
                                      ⟨0, 1, 0⟩ q308) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q348 q349 q57
                                    have q352 := fun (q337 : RankCircuits.Cash.L.D q338 3) => RankCircuits.Cash.L.orClash _ _ _ _ q344 q345 (RankCircuits.Cash.L.negD _ _ _ q350 q337)
                                    have q353 := @RankCircuits.Cash.L.unpackD ℝ q4 q338 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q352)
                                    have q354 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q308) rfl
                                    have q355 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q137) (@Eq.refl Bool true)
                                    have q356 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) rfl
                                    have q357 := @RankCircuits.Cash.Proof.mulL ℝ _ q138 q117 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q341 q9 (RankCircuits.Cash.Proof.node q341 q9) q355 q356
                                      (@RankCircuits.Cash.Proof.aj ℝ q4 q341 q9)
                                    have q358 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q341 q9) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q308)
                                    have q359 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q357 q354 q358
                                    have q360 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q336 (RankCircuits.Cash.Proof.heqMul _ _ _ q353 q359) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                      (@RankCircuits.Cash.Proof.both ℝ _ _ _ q341 q9 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q341) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q9) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                      (@RankCircuits.Cash.Proof.left0 ℝ _ q316 _ _ _ _ q349 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                    have q361 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨0, 76752465607576, 83332⟩) (⟨76752465607576, 0, 83332⟩) rfl
                                    have q362 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨332504719337114318973, 0, 520831249999⟩) (⟨0, 332504719337114318973, 520831249999⟩) rfl
                                    have q363 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q362 q346 q57
                                    have q364 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q217 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                    have q365 := @RankCircuits.Cash.Proof.right1 ℝ _ q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q217) q274 RankCircuits.Cash.Proof.z q9 q364 (@RankCircuits.Cash.Proof.azr ℝ q4 q9)
                                    have q366 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q363 q365 (@RankCircuits.Cash.Proof.azl ℝ q4 q9)
                                    have q367 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q366 q361 (@RankCircuits.Cash.Proof.azr ℝ q4 q9)
                                    have q370 := fun (q1 : ¬10 ^ 4 * e.s ^ 2 ≤ 1) => have q189 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q188 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                      have q190 := (RankCircuits.Cash.L.negD _ _ 1 q175 (RankCircuits.Cash.L.packD _ _ q189) :); have q192 := (fun (q161 : RankCircuits.Cash.L.D q165 6) =>
                                      RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q166 q11 q167 (@RankCircuits.Cash.Proof.azr ℝ q4 q165) _ 1 1 _ q171 (RankCircuits.Cash.L.packD _ _ q47)
                                      (RankCircuits.Cash.L.negD _ _ 2 q173 q190) q161 rfl :); have q193 := (@RankCircuits.Cash.L.unpackD ℝ q4 q165 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q192) :);
                                      have q196 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q193 q194 q195 :); have q293 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q196 q292
                                      (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ q280 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q164 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
                                      (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q299 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q160 q293 q298 :);
                                      have q306 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q142 q299 q305 :);
                                      have q368 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q306 q360 q367 :);
                                      have q369 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q118 q368 q347 :); (RankCircuits.Cash.Proof.hfalse q369 :)
                                    exact Classical.byContradiction q370)
  have hb : 1-tol ≤ (1-10^4*e.s^2) * (1-3*tol/4) := by (set_option backward.isDefEq.respectTransparency false in
                                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                        have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                        have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                        have q7 := fun (q1 : ¬1 - tol ≤ (1 - 10 ^ 4 * e.s ^ 2) * (1 - 3 * tol / 4)) => have q5 : (((1 - 10 ^ 4 * e.s ^ 2) * (1 - 3 * tol / 4)) : ℝ) < (1 - tol) := ((not_le.mp q1) :);
                                                          (lt_irrefl _ (by linear_combination (mul_nonneg (mul_self_nonneg e.s) (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sub_nonneg.mpr ht')) (mul_nonneg
                                                                             (by norm_num : (0 : ℝ) ≤ 40000) (mul_self_nonneg e.s)))) + (1 / 7500) * ht' + (1 / 7500) * q5 : (0 : ℝ) < 0) :)
                                                        exact Classical.byContradiction q7)
  rw [mul_right_comm, mul_right_comm (1-10^4*e.s^2)]
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  apply (mul_le_mul_of_nonneg_right hb hl.left).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hl.lower (sub_nonneg.mpr hs)

end Pack

/-- **Panel activation.** If a packed piece leaves sufficiently little
nominal mass of inputs out, its gate meets the activation criterion. -/
theorem Piece.Packed.ready {P : Piece S} (hp : P.Packed e) (v : e.Valid) (hf : Fits e S)
    {tol : ℝ} (ht : e.s ≤ tol)
    (hw : Up (tol/2) (S.weight Set.univ) (S.weight P.xs)) :
    Ready e S tol P.table where
  gate := hp.good.gate
  nonneg z x y := by unfold table; split <;> decide
  activates := by
    obtain ⟨M,rfl⟩ := hp
    intro U _ h N hh hn hc
    exact ⟨M.cert h, M.cert_valid h v hf hh hn hc, M.claim h v hf hh ht hw⟩

end OAI.NumberTheory.EllipticRank.Housing
