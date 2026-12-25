-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Boxes

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

/-- Share threshold and accuracy. -/
structure Knife where
  t : ℝ
  eta : ℝ
  pos : 0 < eta
  left : eta < t
  right : t + eta < 1

namespace Knife

open Real Filter Stage

variable (d : Knife)

/-- Exponential grid bin. -/
def g (k : ℤ) := exp (k*(d.eta/8))

lemma g_pos (k) : 0 < d.g k := exp_pos _

lemma g_mono : StrictMono d.g :=
  fun _ _ h => exp_lt_exp.mpr (by (set_option backward.isDefEq.respectTransparency false in
                                   rename_i qi1 qi2
                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                   let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                   have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   let q5 : ℝ := Cash.Proof.pre (Int.cast qi1) 1 Cash.Proof.eps
                                   have q6 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q7 := Cash.Proof.both _ _ _ _ _ _ _ q4 q6 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                   have q8 := Cash.Proof.normNeg (Cash.Proof.node (Int.cast qi1) Cash.Proof.eps) _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q7
                                   have q9 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Int.cast qi2) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5))
                                   have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Int.cast qi2)) q8 q9
                                   have q11 := @Cash.Proof.sendGap ℝ q3 ℤ (Cash.embeddingInt ℝ) qi1 qi2 rfl h
                                   have q12 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q10 q11) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q4
                                     (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                   have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                   let q14 := Cash.Proof.pre d.eta 1 Cash.Proof.eps
                                   have q15 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q14)
                                   have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 d.eta) q13 q15
                                   have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 (pos d)
                                   have q18 := Cash.Proof.preR d.eta _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q5)
                                   have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q18 rfl
                                   have q20 := Cash.Proof.preL (Int.cast qi2) _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q14)
                                   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
                                   have q22 := Cash.Proof.mulL _ _ _ _ _ _ q19 q21 (@Cash.Proof.aj ℝ _ _ _)
                                   have q23 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q12 q17 q22
                                   have q24 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                   have q25 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 8) q24
                                   have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsR ℝ q3 q14) rfl
                                   have q27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 d.eta) q25 q26
                                   have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) q18 rfl
                                   have q29 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Int.cast qi1)) (Eq.trans (@Cash.Rules.div_rule ℝ q3 d.eta 8) q27) q28
                                   let q30 := Cash.Proof.pre (Int.cast qi2) 1 q14
                                   have q31 := @Cash.Proof.cLeaf ℝ q3 q30 (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
                                   have q32 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Int.cast qi2)) (Eq.trans (@Cash.Rules.div_rule ℝ q3 d.eta 8) q27)
                                     (@Cash.Proof.mLeaf ℝ _ _ q14 _ _ _ _ q20 rfl)) q31
                                   have q33 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 7⟩ (Cash.Proof.pre d.eta 1 q5)) (Cash.Proof.leaf ⟨0, 1, 7⟩ q30)
                                   have q35 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre d.eta 1 q5)
                                   have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 7⟩) (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
                                   have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 7⟩) (⟨8, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q30) rfl
                                   have q38 := Cash.Proof.mulL _ _ _ _ _ _ q36 q37 (@Cash.Proof.aj ℝ _ _ _)
                                   have q41 := fun (q1 : ¬Int.cast qi1 * (d.eta / 8) < Int.cast qi2 * (d.eta / 8)) => have q34 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q29 q32 q33)
                                     (Cash.Proof.negLT _ _ _ q1) :); have q39 := (Cash.Proof.hmul _ _ _ _ _ q34 (@Cash.Proof.hpos ℝ q3 (⟨8, 0, 0⟩) rfl) q38 :); have q40 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q23 q39
                                     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q30 _ _ rfl) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q40 :)
                                   exact Classical.byContradiction q41))

lemma g_step (k) : d.g k ≤ d.g (k+1) := d.g_mono.monotone (by omega)

lemma g_upper (k) : d.g (k+1) ≤ d.g k + d.eta/4 * d.g k := by
  have e : exp (d.eta/8) ≤ 1 + d.eta/4 := by
    have e := add_one_le_exp (-(d.eta/8))
    rw [exp_neg] at e
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
     let q3 := rexp (d.eta / 8)
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q6 := Cash.Proof.pre d.t 1 Cash.Proof.eps
     have q7 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q8 := Cash.Proof.pre d.eta 1 Cash.Proof.eps
     have q9 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q10 := Cash.Proof.both _ _ _ _ _ _ _ q7 q9 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.aj ℝ _ _ _)) q10
     let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
     have q13 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q12
     let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
     have q15 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q12) q14
     have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q11 (Cash.Proof.right0 _ _ _ _ _ q13 q15)
     have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 (right d)
     have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
     have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 d.eta) q18 (@Cash.Proof.azr ℝ q5 q19)
     have q21 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q20 (pos d)
     have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q8) rfl
     have q23 := Cash.Proof.preR d.eta _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q6)
     have q24 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q23 rfl
     have q25 := Cash.Proof.mulL _ _ _ _ _ _ q22 q24 (@Cash.Proof.ajs ℝ _ q19 _)
     have q26 := Cash.Proof.preB d.eta _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
     have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q26 rfl
     have q28 := Cash.Proof.mulL _ _ _ _ _ _ q25 q27 (@Cash.Proof.ajs ℝ _ _ _)
     have q29 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q30 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 4) q29
     have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
     have q32 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 d.eta) q30 q31
     have q33 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 3⟩ q8)
     have q34 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Eq.trans (@Cash.Rules.div_rule ℝ q5 d.eta 4) q32) q33
     have q35 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q36 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
     have q37 := Cash.Proof.both _ _ _ _ _ _ _ q35 q36 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (Cash.Proof.normNeg _ _ _ q34 q37) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 3⟩) (⟨0, 1, 3⟩) q23 rfl
     have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
     have q42 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q6)
     have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 rfl
     let q44 := Cash.Proof.pre q3 1 q6
     let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
     have q46 := Cash.Proof.mulR _ _ _ _ _ _ q41 q43 (@Cash.Proof.aj ℝ q5 q12 q45)
     let q47 := Cash.Proof.pre d.eta 1 q6
     have q48 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q12 q45) (Cash.Proof.leaf ⟨0, 1, 3⟩ q47)
     have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
     let q50 := Cash.Proof.pre q3 1 Cash.Proof.eps
     have q51 := Cash.Proof.preL d.eta _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q50)
     have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q51 (@Eq.refl Bool true)
     let q53 := Cash.Proof.pre d.eta 1 q50
     let q54 := Cash.Proof.leaf ⟨0, 1, 0⟩ q53
     have q55 := Cash.Proof.mulR _ _ _ _ _ _ q49 q52 (@Cash.Proof.ajs ℝ q5 q19 q54)
     have q56 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) q26 rfl
     have q57 := Cash.Proof.mulR _ _ _ _ _ _ q55 q56 (@Cash.Proof.ajs ℝ _ _ _)
     have q58 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q46 q40 q48) q57 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q12 q45 _ _ _ (@Cash.Proof.aj ℝ _ q45 _) (@Cash.Proof.aj ℝ _ q12 _))
       (@Cash.Proof.right1 ℝ _ q54 q19 _ _ _ (@Cash.Proof.aj ℝ _ _ q19) (@Cash.Proof.aj ℝ _ q54 _)) (@Cash.Proof.aj ℝ _ _ _))
     have q59 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q14 _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ q19 q14 (@Cash.Proof.normAtom ℝ q5 d.eta) q9) (@Cash.Proof.aj ℝ _ _ q14)) (left d)
     have q60 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
     have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q44) (@Eq.refl Bool true)
     let q62 := Cash.Proof.pre d.eta 2 Cash.Proof.eps
     have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨64, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q62) rfl
     let q64 := Cash.Proof.leaf ⟨64, 0, 0⟩ q44
     let q65 := Cash.Proof.leaf ⟨16, 0, 0⟩ q62
     have q66 := Cash.Proof.mulL _ _ _ _ _ _ q61 q63 (@Cash.Proof.aj ℝ q5 q64 q65)
     have q67 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 64, 0⟩ q6) (Cash.Proof.node q64 q65)
     have q68 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsR ℝ q5 q53) (@Eq.refl Bool true)
     have q69 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨64, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q5 q47) rfl
     have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
     have q71 := Cash.Proof.mulL _ _ _ _ _ _ q69 q70 (@Cash.Proof.aj ℝ _ _ _)
     let q72 := Cash.Proof.leaf ⟨0, 64, 0⟩ q53
     have q73 := @Cash.Proof.aj ℝ q5 q72 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 16, 0⟩ q47) (Cash.Proof.leaf ⟨64, 0, 0⟩ q8))
     have q74 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q60 q66 q67) (Cash.Proof.mulL _ _ _ _ _ _ q68 q71 q73) (@Cash.Proof.aj ℝ _ _ _)
     have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 3⟩) (⟨0, 1, 3⟩) q26 rfl
     have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
     have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
     let q79 := Cash.Proof.leaf ⟨1, 0, 0⟩ q53
     have q80 := Cash.Proof.mulR _ _ _ _ _ _ q77 q78 (@Cash.Proof.ajs ℝ q5 q14 q79)
     have q81 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.node q79 q14) (Cash.Proof.leaf ⟨0, 1, 3⟩ q62)
     have q83 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨120, 0, 0⟩) (⟨0, 30, 0⟩) (@Cash.Proof.epsR ℝ q5 q62) rfl
     have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨120, 0, 0⟩) (⟨120, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q53) rfl
     have q85 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨120, 0, 0⟩) (⟨0, 120, 0⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
     let q86 := Cash.Proof.leaf ⟨120, 0, 0⟩ q53
     let q87 := Cash.Proof.leaf ⟨0, 120, 0⟩ q8
     have q88 := Cash.Proof.mulL _ _ _ _ _ _ q84 q85 (@Cash.Proof.aj ℝ q5 q86 q87)
     have q89 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 30, 0⟩ q62) (Cash.Proof.node q86 q87)
     have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
     have q93 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
     have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q50) rfl
     have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q42 rfl
     let q96 := Cash.Proof.leaf ⟨1, 0, 0⟩ q50
     let q97 := Cash.Proof.leaf ⟨0, 1, 0⟩ q44
     have q98 := Cash.Proof.mulL _ _ _ _ _ _ q94 q95 (@Cash.Proof.ajs ℝ q5 q96 q97)
     let q99 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
     let q100 := Cash.Proof.node q97 q96
     have q101 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q91 q92 q93) q98 (@Cash.Proof.aj ℝ q5 q99 q100)
     have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsL ℝ q5 q8) rfl
     have q103 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) q23 rfl
     have q104 := Cash.Proof.mulL _ _ _ _ _ _ q102 q103 (@Cash.Proof.ajs ℝ _ _ _)
     let q105 := Cash.Proof.leaf ⟨1, 0, 3⟩ q47
     have q106 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q99 q100) (Cash.Proof.node q105 (Cash.Proof.leaf ⟨0, 1, 3⟩ q8))
     have q107 := @Cash.Proof.aj ℝ q5 q96 (Cash.Proof.leaf ⟨1, 0, 3⟩ q62)
     let q108 := Cash.Proof.node q96 (Cash.Proof.leaf ⟨1, 0, 3⟩ q62)
     have q109 := Cash.Proof.left1 _ _ _ _ _ q107 (@Cash.Proof.aj ℝ q5 q97 q108)
     let q110 := Cash.Proof.node q97 q108
     have q111 := Cash.Proof.left1 _ _ _ _ _ q109 (@Cash.Proof.aj ℝ q5 q99 q110)
     have q112 := @Cash.Proof.aLeaf ℝ q5 q8 (⟨0, 1, 3⟩) (⟨1, 0, 0⟩) (⟨3, 0, 3⟩) rfl
     let q113 := Cash.Proof.leaf ⟨3, 0, 3⟩ q8
     let q114 := Cash.Proof.node q105 q113
     have q115 := @Cash.Proof.left1 ℝ _ q105 (Cash.Proof.leaf ⟨0, 1, 3⟩ q8) q19 q113 q114 q112 (@Cash.Proof.aj ℝ q5 q105 q113)
     have q116 := Cash.Proof.right1 _ _ _ _ _ q115 (@Cash.Proof.aj ℝ q5 q54 q114)
     have q117 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q99 q110) (Cash.Proof.node q54 q114)
     have q118 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q101 q104 q106) q57 (Cash.Proof.both _ _ _ _ _ _ _ q111 q116 q117)
     have q119 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsR ℝ q5 q44) rfl
     have q120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q50) (@Eq.refl Bool true)
     let q121 := Cash.Proof.leaf ⟨64, 0, 0⟩ q50
     have q122 := Cash.Proof.mulL _ _ _ _ _ _ q120 q63 (@Cash.Proof.aj ℝ q5 q121 q65)
     let q123 := Cash.Proof.leaf ⟨0, 64, 0⟩ q44
     let q124 := Cash.Proof.node q121 q65
     have q125 := Cash.Proof.mulL _ _ _ _ _ _ q119 q122 (@Cash.Proof.aj ℝ q5 q123 q124)
     have q126 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
     have q128 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 64, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨64, 0, 0⟩ q6)
     let q129 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨64, 0, 0⟩ q6)
     let q130 := Cash.Proof.node q123 q124
     have q131 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q126 q127 q128) q125 (@Cash.Proof.aj ℝ q5 q129 q130)
     have q132 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨64, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q47) rfl
     have q133 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 3⟩) (⟨64, 0, 0⟩) (⟨48, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
     have q134 := Cash.Proof.mulL _ _ _ _ _ _ q132 q133 (@Cash.Proof.aj ℝ _ _ _)
     let q135 := Cash.Proof.leaf ⟨16, 0, 0⟩ q47
     let q136 := Cash.Proof.node q135 (Cash.Proof.leaf ⟨48, 0, 0⟩ q8)
     have q137 := Cash.Proof.mulL _ _ _ _ _ _ q68 q134 (@Cash.Proof.aj ℝ q5 q72 q136)
     have q138 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q129 q130) (Cash.Proof.node q72 q136)
     have q140 := @Cash.Proof.aLeaf ℝ q5 q62 (⟨0, 30, 0⟩) (⟨16, 0, 0⟩) (⟨0, 14, 0⟩) rfl
     let q141 := Cash.Proof.leaf ⟨0, 14, 0⟩ q62
     let q142 := Cash.Proof.node q121 q141
     have q143 := @Cash.Proof.right1 ℝ _ q121 q65 (Cash.Proof.leaf ⟨0, 30, 0⟩ q62) q141 q142 q140 (@Cash.Proof.aj ℝ q5 q121 q141)
     have q144 := Cash.Proof.right1 _ _ _ _ _ q143 (@Cash.Proof.aj ℝ q5 q123 q142)
     let q145 := Cash.Proof.node q123 q142
     have q146 := Cash.Proof.right1 _ _ _ _ _ q144 (@Cash.Proof.aj ℝ q5 q129 q145)
     have q147 := @Cash.Proof.aLeaf ℝ q5 q53 (⟨120, 0, 0⟩) (⟨0, 64, 0⟩) (⟨56, 0, 0⟩) rfl
     have q148 := @Cash.Proof.aLeaf ℝ q5 q8 (⟨0, 120, 0⟩) (⟨48, 0, 0⟩) (⟨0, 72, 0⟩) rfl
     let q149 := Cash.Proof.leaf ⟨0, 72, 0⟩ q8
     let q150 := Cash.Proof.node q135 q149
     have q151 := @Cash.Proof.right1 ℝ _ q135 (Cash.Proof.leaf ⟨48, 0, 0⟩ q8) q87 q149 q150 q148 (@Cash.Proof.aj ℝ q5 q135 q149)
     let q152 := Cash.Proof.leaf ⟨56, 0, 0⟩ q53
     have q153 := Cash.Proof.both _ _ _ _ _ _ _ q147 q151 (@Cash.Proof.aj ℝ q5 q152 q150)
     have q154 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q129 q145) (Cash.Proof.node q152 q150)
     have q156 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) rfl
     have q157 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨0, 64, 0⟩ Cash.Proof.eps)
     have q158 := @Cash.Proof.cLeaf ℝ q5 q44 (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
     have q159 := @Cash.Proof.aLeaf ℝ q5 q62 (⟨16, 0, 0⟩) (⟨0, 14, 0⟩) (⟨2, 0, 0⟩) rfl
     let q160 := Cash.Proof.leaf ⟨2, 0, 0⟩ q62
     let q161 := Cash.Proof.node q121 q160
     have q162 := @Cash.Proof.right1 ℝ _ q121 q141 q65 q160 q161 q159 (@Cash.Proof.aj ℝ q5 q121 q160)
     have q163 := Cash.Proof.both _ _ _ _ _ _ _ q158 q162 (@Cash.Proof.azl ℝ q5 q161)
     have q164 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 64, 0⟩ Cash.Proof.eps) q161
     have q165 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q156 q157) q163 q164
     have q166 := @Cash.Proof.aLeaf ℝ q5 q53 (⟨0, 64, 0⟩) (⟨56, 0, 0⟩) (⟨0, 8, 0⟩) rfl
     have q167 := @Cash.Proof.cLeaf ℝ q5 q47 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
     have q168 := @Cash.Proof.aLeaf ℝ q5 q8 (⟨64, 0, 0⟩) (⟨0, 72, 0⟩) (⟨0, 8, 0⟩) rfl
     let q169 := Cash.Proof.leaf ⟨0, 8, 0⟩ q8
     have q170 := Cash.Proof.both _ _ _ _ _ _ _ q167 q168 (@Cash.Proof.azl ℝ q5 q169)
     let q171 := Cash.Proof.leaf ⟨0, 8, 0⟩ q53
     have q172 := Cash.Proof.both _ _ _ _ _ _ _ q166 q170 (@Cash.Proof.aj ℝ q5 q171 q169)
     have q173 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ Cash.Proof.eps) q161) (Cash.Proof.node q171 q169)
     have q176 := @Cash.Proof.cLeaf ℝ q5 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q177 := Cash.Proof.leaf ⟨0, 1, 0⟩ q50
     have q178 := @Cash.Proof.normNeg ℝ _ q3 q96 q177 (@Cash.Proof.normAtom ℝ q5 q3) q176
     have q179 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q178 (@Cash.Proof.azl ℝ q5 q177)
     have q181 := fun (q175 : q3 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q179 q175
     have q183 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ q5 (q3⁻¹))
     let q184 := Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps
     have q185 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q184)
     have q186 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q185 (@Eq.refl Bool true)
     have q187 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q183 q186
     let q188 := Cash.Proof.pre q3 1 q184
     have q189 := @Cash.Proof.cLeaf ℝ q5 q188 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q190 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q187 q189) (@Cash.Proof.aj ℝ _ _ _)
     have q192 := fun (q182 : q3 * q3⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q190 q182
     have q193 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q3))
     have q195 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q18 (@Cash.Proof.azr ℝ q5 q96)
     have q196 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q195 (exp_pos (d.eta / 8))
     have q197 := @Cash.Proof.cLeaf ℝ q5 q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q199 := fun (q194 : Cash.Proof.Holds Cash.Proof.Kind.eq q177) => have q198 := (@Cash.Proof.hadd ℝ _ Cash.Proof.Kind.eq Cash.Proof.Kind.gt q177 q96 Cash.Proof.z q194 q196 q197 :); (Cash.Proof.hfalse q198 :)
     have q200 := Or.resolve_left (Or.imp q181 q192 (And.right (And.right q193))) q199
     have q201 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q202 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsR ℝ q5 q188) (@Eq.refl Bool true)
     have q203 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨64, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 64, 0⟩ q188)
     have q204 := Cash.Proof.heqMul _ _ _ q200 (Cash.Proof.mulL _ _ _ _ _ _ q201 q202 q203)
     have q205 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q206 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 8) q205
     have q207 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
     have q208 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 d.eta) q206 q207
     have q209 := Eq.trans (@Cash.Rules.div_rule ℝ q5 d.eta 8) q208
     have q210 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
     have q211 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 7⟩ q8) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     have q212 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q209 q210) (@Cash.Proof.normOne ℝ q5) q211
     have q213 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
     have q214 := Cash.Proof.both _ _ _ _ _ _ _ q35 q213 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q215 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (q3⁻¹)) (Cash.Proof.normNeg _ _ _ q212 q214) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q216 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q215 e
     have q217 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q50) rfl
     have q218 := Cash.Proof.preR d.eta _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q50)
     have q219 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) q218 (@Eq.refl Bool true)
     let q220 := Cash.Proof.leaf ⟨1, 0, 7⟩ q53
     let q221 := Cash.Proof.leaf ⟨1, 0, 0⟩ q188
     have q222 := Cash.Proof.mulR _ _ _ _ _ _ q219 q186 (@Cash.Proof.ajs ℝ q5 q220 q221)
     have q223 := @Cash.Proof.aj ℝ q5 q177 (Cash.Proof.node q221 q220)
     have q224 := Cash.Proof.hmul _ _ _ _ _ q196 q216 (Cash.Proof.mulR _ _ _ _ _ _ q217 q222 q223)
     have q225 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsR ℝ q5 q50) rfl
     have q226 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q188) rfl
     have q227 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 7⟩) (⟨64, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q53) rfl
     let q228 := Cash.Proof.leaf ⟨64, 0, 0⟩ q188
     let q229 := Cash.Proof.leaf ⟨8, 0, 0⟩ q53
     have q230 := Cash.Proof.mulL _ _ _ _ _ _ q226 q227 (@Cash.Proof.aj ℝ q5 q228 q229)
     let q231 := Cash.Proof.leaf ⟨0, 64, 0⟩ q50
     have q232 := @Cash.Proof.aj ℝ q5 q231 (Cash.Proof.node q228 q229)
     have q233 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q224 (@Cash.Proof.hpos ℝ q5 (⟨64, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q225 q230 q232)
     have q234 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q204 q233 (@Cash.Proof.both ℝ _ _ _ q231 _ _ q229 _ (@Cash.Proof.aj ℝ _ _ q231) (@Cash.Proof.right0 ℝ _ q228 q229 _ _ q229 (@Cash.Proof.cLeaf ℝ _ q188 _ _ (@Eq.refl Bool true))
       (@Cash.Proof.azl ℝ _ q229)) (@Cash.Proof.aj ℝ _ _ q229))
     have q235 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) (⟨7, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
     have q236 := Cash.Proof.hmul _ _ _ _ _ q21 (@Cash.Proof.hpos ℝ q5 (⟨7, 0, 0⟩) rfl) q235
     have q237 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
     have q238 := Cash.Proof.mulL _ _ _ _ _ _ q237 q27 (@Cash.Proof.ajs ℝ _ _ _)
     let q239 := Cash.Proof.leaf ⟨1, 0, 0⟩ q47
     let q240 := Cash.Proof.leaf ⟨7, 0, 0⟩ q8
     have q241 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q62) (Cash.Proof.node q239 q240)
     have q242 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q239 q240) q241
     have q243 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q59 q21 q238) q236 q242
     have q244 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q234 q243 (@Cash.Proof.both ℝ _ _ q229 _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ q231 _ _ _ (@Cash.Proof.aj ℝ _ q231 _) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.aj ℝ _ q229 _) (@Cash.Proof.aj ℝ _ _ _))
     have q245 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) rfl
     have q246 := @Cash.Proof.cLeaf ℝ q5 q50 (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
     have q247 := @Cash.Proof.aLeaf ℝ q5 q62 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q248 := Cash.Proof.leaf ⟨1, 0, 0⟩ q62
     have q249 := @Cash.Proof.both ℝ _ q121 q160 q231 (Cash.Proof.leaf ⟨0, 1, 0⟩ q62) Cash.Proof.z q248 q248 q246 q247 (@Cash.Proof.azl ℝ q5 q248)
     have q250 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 64, 0⟩ Cash.Proof.eps) q161 (Cash.Proof.leaf ⟨64, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q231 (Cash.Proof.leaf ⟨0, 1, 0⟩ q62)) Cash.Proof.z q248 q248 q245 q249
       (@Cash.Proof.azl ℝ q5 q248)
     have q251 := @Cash.Proof.cLeaf ℝ q5 q53 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
     have q252 := @Cash.Proof.aLeaf ℝ q5 q8 (⟨0, 8, 0⟩) (⟨7, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q253 := Cash.Proof.node q239 q14
     have q254 := @Cash.Proof.right1 ℝ _ q239 q240 q169 q14 q253 q252 (@Cash.Proof.aj ℝ q5 q239 q14)
     have q255 := Cash.Proof.both _ _ _ _ _ _ _ q251 q254 (@Cash.Proof.azl ℝ q5 q253)
     have q256 := Cash.Proof.both _ _ _ _ _ _ _ q250 q255 (@Cash.Proof.aj ℝ q5 q248 q253)
     have q259 := fun (q1 : ¬q3 ≤ 1 + d.eta / 4) => have q39 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q38 (@Cash.Proof.negLE ℝ _ q3 _ q1) :); have q75 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _
       (Cash.Proof.hmul _ _ _ _ _ q59 q39 q58) (@Cash.Proof.hpos ℝ q5 (⟨64, 0, 0⟩) rfl) q74 :); have q82 := (Cash.Proof.hmul _ _ _ _ _ q21 q39 (Cash.Proof.mulR _ _ _ _ _ _ q80 q76 q81) :);
       have q90 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q82 (@Cash.Proof.hpos ℝ q5 (⟨120, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q83 q88 q89) :); have q139 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _
       (Cash.Proof.hmul _ _ _ _ _ q17 q39 q118) (@Cash.Proof.hpos ℝ q5 (⟨64, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q131 q137 q138) :); have q155 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q90 q139
       (Cash.Proof.both _ _ _ _ _ _ _ q146 q153 q154) :); have q174 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q75 q155 (Cash.Proof.both _ _ _ _ _ _ _ q165 q172 q173) :);
       have q257 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q174 q244 q256 :); have q258 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q17 q21 q28) q257
       (@Cash.Proof.both ℝ _ _ _ q248 q253 _ _ _ (@Cash.Proof.cLeaf ℝ _ q62 _ _ (@Eq.refl Bool true)) (@Cash.Proof.both ℝ _ _ q19 q239 q14 _ _ _ (@Cash.Proof.cLeaf ℝ _ q47 _ _ (@Eq.refl Bool true)) q9 (@Cash.Proof.azl ℝ q5 Cash.Proof.z))
       (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q258 :)
     exact Classical.byContradiction q259)
  unfold g
  rw [Int.cast_add,Int.cast_one,add_mul,one_mul,exp_add]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
   let q3 := d.eta / 8
   let q4 := rexp q3
   let q5 := rexp (Int.cast k * q3)
   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let q7 := d.eta / 4 * q5
   let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q9 := @Cash.Proof.certify _ q8 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
     (exp_pos (Int.cast k * q3))
   have q10 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q11 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q8 4) q10
   let q12 := Cash.Proof.pre d.eta 1 Cash.Proof.eps
   have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q8 q12) rfl
   have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 d.eta) q11 q13
   let q15 := Cash.Proof.leaf ⟨1, 0, 3⟩ q12
   have q16 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q15
   have q17 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) (Eq.trans (@Cash.Rules.div_rule ℝ q8 d.eta 4) q14) q16
   let q18 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q19 := @Cash.Proof.cLeaf ℝ q8 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q4) q19
   let q21 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
   have q22 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q21
   have q23 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q21) q15
   have q24 := Cash.Proof.normSub _ _ _ _ _ q17 q20 (Cash.Proof.left0 _ _ _ _ _ q22 q23)
   have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 e
   let q26 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q26) (@Eq.refl Bool true)
   have q28 := @Cash.Proof.preL ℝ _ q5 Cash.Proof.eps q18 q18 1 (@Cash.Proof.epsL ℝ q8 q18)
   have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q28 (@Eq.refl Bool true)
   let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q26
   let q31 := Cash.Proof.pre q5 1 q18
   let q32 := Cash.Proof.leaf ⟨0, 1, 0⟩ q31
   have q33 := Cash.Proof.mulR _ _ _ _ _ _ q27 q29 (@Cash.Proof.ajs ℝ q8 q30 q32)
   have q34 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q12)
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) q34 rfl
   let q36 := Cash.Proof.pre q5 1 q12
   let q37 := Cash.Proof.leaf ⟨1, 0, 3⟩ q36
   have q38 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.node q32 q30) q37
   have q39 := Cash.Proof.hmul _ _ _ _ _ q9 q25 (Cash.Proof.mulR _ _ _ _ _ _ q33 q35 q38)
   have q40 := Cash.Proof.preR q5 _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q12)
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) q40 rfl
   have q42 := @Cash.Proof.normMul ℝ _ (d.eta / 4) q5 q15 q30 q37 (Eq.trans (@Cash.Rules.div_rule ℝ q8 d.eta 4) q14) (@Cash.Proof.normAtom ℝ q8 q5) q41
   have q43 := @Cash.Proof.normAdd ℝ _ q5 q7 q30 q37 (Cash.Proof.node q37 q30) (@Cash.Proof.normAtom ℝ q8 q5) q42 (@Cash.Proof.ajs ℝ q8 q30 q37)
   have q44 := @Cash.Proof.cLeaf ℝ q8 q36 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
   have q45 := @Cash.Proof.cLeaf ℝ q8 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q46 := Cash.Proof.leaf ⟨0, 1, 3⟩ q36
   let q47 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
   have q48 := @Cash.Proof.both ℝ _ q37 q30 q46 q47 Cash.Proof.z Cash.Proof.z Cash.Proof.z q44 q45 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
   let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ q31
   have q51 := @Cash.Proof.normMul ℝ _ q5 q4 q30 (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) q50 (@Cash.Proof.normAtom ℝ q8 q5) (@Cash.Proof.normAtom ℝ q8 q4) q49
   have q52 := @Cash.Proof.aj ℝ q8 q46 (Cash.Proof.node q50 q47)
   have q53 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q50 q47) q52
   have q54 := Cash.Proof.normSub _ _ _ _ _ q51 (Cash.Proof.normNeg _ _ _ q43 q48) q53
   have q57 := fun (q1 : ¬rexp (Int.cast k * q3) * q4 ≤ q5 + q7) => have q55 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q54 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q56 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q39 q55
     (@Cash.Proof.both ℝ _ q37 _ q46 _ _ _ _ q44 (@Cash.Proof.both ℝ _ q32 q30 q50 q47 _ _ _ (@Cash.Proof.cLeaf ℝ _ q31 _ _ (@Eq.refl Bool true)) q45 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) :);
     (Cash.Proof.hfalse q56 :)
   exact Classical.byContradiction q57)

/-- Output slope threshold. -/
def threshold (k j : ℤ) := d.t * d.g k - (1-d.t) * d.g j

def lo (r : ℝ) := (d.t-d.eta)*r
def hi (r : ℝ) := (d.t+d.eta)*r

variable {a b r : ℝ}

lemma lo_pos (hr : 0 < r) : 0 < d.lo r := by unfold lo; (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                         have q3 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre r 1 Cash.Proof.eps)
                                                         have q4 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL d.eta _ _ _ 1 q3) rfl
                                                         have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d.t _ _ _ 1 q3) rfl
                                                         have q6 := Cash.Proof.mulL _ _ _ _ _ _ q4 q5 (@Cash.Proof.aj ℝ _ _ _)
                                                         have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
                                                           (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q2 r) q6
                                                         have q8 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre d.eta 1 (Cash.Proof.pre r 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre d.t 1 (Cash.Proof.pre r 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q10 := Cash.Proof.both _ _ _ _ _ _ _ q8 q9 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                         have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q7 q10) (@Cash.Proof.azl ℝ _ _)
                                                         have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre d.eta 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 d.eta) q13
                                                         have q15 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d.t 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre d.eta 1 Cash.Proof.eps))
                                                         have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 d.t) q14 q15
                                                         have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 (left d)
                                                         have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                         have q19 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps))
                                                         have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 r) q18 q19
                                                         have q21 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q20 hr
                                                         have q23 := fun (q1 : ¬0 < (d.t - d.eta) * r) => have q12 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 (Cash.Proof.negLT _ _ _ q1) :);
                                                           have q22 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.hmul _ _ _ _ _ q17 q21 q6) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                           (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q22 :)
                                                         exact Classical.byContradiction q23)

lemma sep (hr : 0 < r) : d.lo r < d.hi r := by unfold lo hi; (set_option backward.isDefEq.respectTransparency false in
                                                              let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                              have q3 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre r 1 Cash.Proof.eps)
                                                              have q4 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL d.eta _ _ _ 1 q3) rfl
                                                              have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d.t _ _ _ 1 q3) rfl
                                                              have q6 := Cash.Proof.mulL _ _ _ _ _ _ q4 q5 (@Cash.Proof.aj ℝ _ _ _)
                                                              have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
                                                                (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q2 r) q6
                                                              have q8 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d.t 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d.eta 1 Cash.Proof.eps))
                                                              have q9 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 d.t) (@Cash.Proof.normAtom ℝ q2 d.eta) q8
                                                              have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d.eta _ _ _ 1 q3) rfl
                                                              have q11 := Cash.Proof.mulL _ _ _ _ _ _ q10 q5 (@Cash.Proof.aj ℝ _ _ _)
                                                              have q12 := Cash.Proof.normMul _ _ _ _ _ q9 (@Cash.Proof.normAtom ℝ q2 r) q11
                                                              have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre d.eta 1 (Cash.Proof.pre r 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q14 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre d.t 1 (Cash.Proof.pre r 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q15 := Cash.Proof.both _ _ _ _ _ _ _ q13 q14 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                              have q16 := @Cash.Proof.aLeaf ℝ q2 (Cash.Proof.pre d.eta 1 (Cash.Proof.pre r 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                              have q17 := Cash.Proof.both _ _ _ _ _ _ _ q16 q14 (@Cash.Proof.azr ℝ _ _)
                                                              have q18 := Cash.Proof.normSub _ _ _ _ _ q7 (Cash.Proof.normNeg _ _ _ q12 q15) q17
                                                              have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                              have q21 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d.eta 1 Cash.Proof.eps))
                                                              have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 d.eta) q20 q21
                                                              have q23 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q22 (pos d)
                                                              have q24 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps))
                                                              have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 r) q20 q24
                                                              have q26 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 hr
                                                              have q27 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre d.eta 1 (Cash.Proof.pre r 1 Cash.Proof.eps))
                                                              have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q27 rfl
                                                              have q29 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q23 q26 q10) (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q28
                                                              have q30 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre d.eta 1 (Cash.Proof.pre r 1 Cash.Proof.eps)) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                              have q32 := fun (q1 : ¬(d.t - d.eta) * r < (d.t + d.eta) * r) => have q19 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 (Cash.Proof.negLT _ _ _ q1) :);
                                                                have q31 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q19 q29 q30 :); (Cash.Proof.hfalse q31 :)
                                                              exact Classical.byContradiction q32)

lemma hi_pos (hr : 0 < r) : 0 < d.hi r := (d.lo_pos hr).trans (d.sep hr)

lemma room (hr : 0 < r) : d.hi r < r := by unfold hi; (set_option backward.isDefEq.respectTransparency false in
                                                       let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                       have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                       have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps))
                                                       have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 r) q3 q4
                                                       have q6 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q5 hr
                                                       have q7 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre d.eta 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q8 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre d.t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q9 := Cash.Proof.both _ _ _ _ _ _ _ q7 q8 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                       have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.ajs ℝ _ _ _)) q9
                                                       have q11 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre d.eta 1 Cash.Proof.eps))
                                                       have q12 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre d.eta 1 Cash.Proof.eps))) (Cash.Proof.leaf
                                                         ⟨0, 1, 0⟩ (Cash.Proof.pre d.t 1 Cash.Proof.eps))
                                                       have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q10 (Cash.Proof.right0 _ _ _ _ _ q11 q12)
                                                       have q14 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 (right d)
                                                       have q15 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre r 1 Cash.Proof.eps)
                                                       have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                                                       have q17 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre d.eta 1 Cash.Proof.eps)
                                                       have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL r _ _ _ 1 q17) rfl
                                                       have q19 := Cash.Proof.mulR _ _ _ _ _ _ q16 q18 (@Cash.Proof.ajs ℝ _ _ _)
                                                       have q20 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre d.t 1 Cash.Proof.eps)
                                                       have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL r _ _ _ 1 q20) rfl
                                                       have q22 := Cash.Proof.mulR _ _ _ _ _ _ q19 q21 (@Cash.Proof.ajs ℝ _ _ _)
                                                       have q23 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre d.eta 1 Cash.Proof.eps)
                                                       have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR r _ _ _ 1 q23) rfl
                                                       have q25 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre d.t 1 Cash.Proof.eps)
                                                       have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR r _ _ _ 1 q25) rfl
                                                       have q27 := Cash.Proof.mulL _ _ _ _ _ _ q24 q26 (@Cash.Proof.ajs ℝ _ _ _)
                                                       have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.ajs ℝ _ _ _))
                                                         (@Cash.Proof.normAtom ℝ q2 r) q27
                                                       have q29 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 r) q29
                                                       have q31 := Cash.Proof.normSub _ _ _ _ _ q28 q30 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                       have q34 := fun (q1 : ¬(d.t + d.eta) * r < r) => have q32 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q31 (Cash.Proof.negLT _ _ _ q1) :);
                                                         have q33 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q6 q14 q22) q32 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                         (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q29 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q33 :)
                                                       exact Classical.byContradiction q34)

lemma threshold_lt (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b=r)
    (h : d.hi r ≤ a) (k j) :
    d.threshold k j * r < d.g k * a + -d.g (j+1) * b := by
  subst r
  unfold hi at h
  unfold threshold
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := g d k
   let q3 := g d (j + 1)
   let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   let q6 := Cash.Proof.pre d.eta 1 Cash.Proof.eps
   have q7 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
   have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 d.eta) q5 q7
   have q9 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q8 (pos d)
   let q10 := Cash.Proof.pre (g d j) 1 Cash.Proof.eps
   let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (g d j)) q5 (@Cash.Proof.azr ℝ q4 q11)
   have q13 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (g_pos d j)
   have q14 := Cash.Proof.preR (g d j) _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q6)
   have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
   have q16 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
   have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 a) q5 q16
   have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 ha
   let q19 := Cash.Proof.pre (g d j) 1 q6
   have q20 := Cash.Proof.preR a _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q19)
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 (@Eq.refl Bool true)
   have q22 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q9 q13 q15) q18 q21
   have q23 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ a b _ _ _ (@Cash.Proof.normAtom ℝ q4 a) (@Cash.Proof.normAtom ℝ _ b) (@Cash.Proof.aj ℝ _ _ _)) q5
     (@Cash.Proof.azr ℝ _ _)) hr
   have q24 := Cash.Proof.preR b _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q19)
   have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
   let q26 := Cash.Proof.pre a 1 q19
   let q27 := Cash.Proof.pre b 1 q19
   let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
   have q29 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) q28
   have q30 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q9 q13 q15) q23 (Cash.Proof.mulR _ _ _ _ _ _ q21 q25 q29)
   have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q27) (@Eq.refl Bool true)
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q26) (@Eq.refl Bool true)
   let q33 := Cash.Proof.leaf ⟨3, 0, 0⟩ q27
   let q34 := Cash.Proof.leaf ⟨3, 0, 0⟩ q26
   have q35 := Cash.Proof.mulL _ _ _ _ _ _ q31 q32 (@Cash.Proof.aj ℝ q4 q33 q34)
   have q36 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q30 (@Cash.Proof.hpos ℝ q4 (⟨3, 0, 0⟩) rfl) q35
   have q37 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
   have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b) q5 q37
   have q39 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q38 hb
   have q40 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q42 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 4) q41
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q4 q6) rfl
   have q44 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 d.eta) q42 q43
   have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) q14 rfl
   let q46 := Cash.Proof.leaf ⟨1, 0, 3⟩ q19
   have q47 := @Cash.Proof.normMul ℝ _ (d.eta / 4) (g d j) (Cash.Proof.leaf ⟨1, 0, 3⟩ q6) q11 q46 (Eq.trans (@Cash.Rules.div_rule ℝ q4 d.eta 4) q44) (@Cash.Proof.normAtom ℝ q4 (g d j)) q45
   have q48 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (g d j)) q47 (@Cash.Proof.aj ℝ q4 q11 q46)
   have q49 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q50 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) q49
   let q51 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)
   have q52 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q51 q11) q46
   have q53 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q11 q51) q52
   have q54 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q48 q50 q53) (g_upper d j)
   have q55 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q10)
   have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q55 rfl
   have q57 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre b 1 Cash.Proof.eps)
   have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q3 _ _ _ 1 q57) rfl
   let q59 := Cash.Proof.pre q3 1 (Cash.Proof.pre b 1 Cash.Proof.eps)
   let q60 := Cash.Proof.leaf ⟨0, 1, 0⟩ q59
   let q61 := Cash.Proof.pre b 1 q10
   let q62 := Cash.Proof.leaf ⟨1, 0, 0⟩ q61
   have q63 := Cash.Proof.mulR _ _ _ _ _ _ q58 q56 (@Cash.Proof.ajs ℝ q4 q60 q62)
   have q64 := @Cash.Proof.preL ℝ _ b Cash.Proof.eps q19 q19 1 (@Cash.Proof.epsL ℝ q4 q19)
   have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) q64 (@Eq.refl Bool true)
   have q66 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node q62 q60) (Cash.Proof.leaf ⟨1, 0, 3⟩ q27)
   have q67 := Cash.Proof.hmul _ _ _ _ _ q39 q54 (Cash.Proof.mulR _ _ _ _ _ _ q63 q65 q66)
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q27) rfl
   have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q61) rfl
   have q70 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q4 q59) (@Eq.refl Bool true)
   let q71 := Cash.Proof.leaf ⟨4, 0, 0⟩ q61
   let q72 := Cash.Proof.leaf ⟨0, 4, 0⟩ q59
   have q73 := Cash.Proof.mulL _ _ _ _ _ _ q69 q70 (@Cash.Proof.aj ℝ q4 q71 q72)
   have q74 := @Cash.Proof.aj ℝ q4 q28 (Cash.Proof.node q71 q72)
   have q75 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q67 (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q68 q73 q74)
   have q76 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
   have q77 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q5 q76
   have q78 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q77 (g_pos d k)
   have q79 := Cash.Proof.preR a _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q6)
   have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q79 rfl
   let q81 := Cash.Proof.pre d.t 1 Cash.Proof.eps
   have q82 := Cash.Proof.preR a _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q81)
   have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q82 rfl
   have q84 := Cash.Proof.mulL _ _ _ _ _ _ q80 q83 (@Cash.Proof.aj ℝ _ _ _)
   have q85 := Cash.Proof.preR b _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q6)
   have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 rfl
   have q87 := Cash.Proof.preR b _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q81)
   have q88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q87 rfl
   have q89 := Cash.Proof.mulL _ _ _ _ _ _ q86 q88 (@Cash.Proof.aj ℝ _ _ _)
   let q90 := Cash.Proof.pre a 1 q6
   let q91 := Cash.Proof.pre a 1 q81
   let q92 := Cash.Proof.pre b 1 q6
   let q93 := Cash.Proof.pre b 1 q81
   have q94 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q90) (Cash.Proof.leaf ⟨1, 0, 0⟩ q91)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q92) (Cash.Proof.leaf ⟨1, 0, 0⟩ q93))
   have q95 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ q4 d.eta) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAdd ℝ _ a b _ _ _ (@Cash.Proof.normAtom ℝ q4 a)
     (@Cash.Proof.normAtom ℝ q4 b) (@Cash.Proof.aj ℝ _ _ _)) (Cash.Proof.mulR _ _ _ _ _ _ q84 q89 q94)
   have q96 := @Cash.Proof.cLeaf ℝ q4 q92 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q97 := @Cash.Proof.cLeaf ℝ q4 q93 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q98 := Cash.Proof.both _ _ _ _ _ _ _ q96 q97 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q99 := @Cash.Proof.cLeaf ℝ q4 q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q100 := @Cash.Proof.cLeaf ℝ q4 q91 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q101 := Cash.Proof.both _ _ _ _ _ _ _ q99 q100 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q102 := Cash.Proof.both _ _ _ _ _ _ _ q98 q101 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q103 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 a) (Cash.Proof.normNeg _ _ _ q95 q102) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ _ _))
   have q104 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q103 h
   have q105 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre a 1 Cash.Proof.eps)
   have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q105) rfl
   have q107 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q93)
   have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q107 rfl
   let q109 := Cash.Proof.pre q2 1 (Cash.Proof.pre a 1 Cash.Proof.eps)
   let q110 := Cash.Proof.leaf ⟨1, 0, 0⟩ q109
   let q111 := Cash.Proof.pre q2 1 q93
   let q112 := Cash.Proof.leaf ⟨0, 1, 0⟩ q111
   have q113 := Cash.Proof.mulR _ _ _ _ _ _ q106 q108 (@Cash.Proof.ajs ℝ q4 q110 q112)
   have q114 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q92)
   have q115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q114 rfl
   let q116 := Cash.Proof.pre q2 1 q92
   have q117 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q116) (Cash.Proof.node q112 q110)
   have q118 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q90)
   have q119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q118 rfl
   have q120 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q91)
   have q121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q120 rfl
   let q122 := Cash.Proof.pre q2 1 q90
   let q123 := Cash.Proof.pre q2 1 q91
   have q124 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q122) (Cash.Proof.leaf ⟨0, 1, 0⟩ q123)
   have q125 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q115 q113 q117) (Cash.Proof.mulR _ _ _ _ _ _ q119 q121 q124) (@Cash.Proof.ajs ℝ _ _ _)
   have q126 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q4 q116) (@Eq.refl Bool true)
   have q127 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q4 q111) (@Eq.refl Bool true)
   have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q109) rfl
   let q129 := Cash.Proof.leaf ⟨0, 4, 0⟩ q111
   let q130 := Cash.Proof.leaf ⟨4, 0, 0⟩ q109
   have q131 := Cash.Proof.mulL _ _ _ _ _ _ q127 q128 (@Cash.Proof.aj ℝ q4 q129 q130)
   let q132 := Cash.Proof.leaf ⟨0, 4, 0⟩ q116
   let q133 := Cash.Proof.node q129 q130
   have q134 := Cash.Proof.mulL _ _ _ _ _ _ q126 q131 (@Cash.Proof.aj ℝ q4 q132 q133)
   have q135 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q4 q122) (@Eq.refl Bool true)
   have q136 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q4 q123) (@Eq.refl Bool true)
   let q137 := Cash.Proof.leaf ⟨0, 4, 0⟩ q122
   let q138 := Cash.Proof.leaf ⟨0, 4, 0⟩ q123
   have q139 := Cash.Proof.mulL _ _ _ _ _ _ q135 q136 (@Cash.Proof.aj ℝ q4 q137 q138)
   have q140 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q137 q138) (Cash.Proof.node q132 q133)
   have q141 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q78 q104 q125) (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q139 q134 q140)
   let q142 := Cash.Proof.node q138 q28
   have q143 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q28 q138) (@Cash.Proof.aj ℝ q4 q137 q142)
   let q144 := Cash.Proof.node q132 q71
   have q145 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q71 q132) (@Cash.Proof.aj ℝ q4 q144 q133)
   let q146 := Cash.Proof.node q144 q133
   have q147 := Cash.Proof.left0 _ _ _ _ _ q145 (@Cash.Proof.aj ℝ q4 q146 q72)
   have q148 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q137 q142) (Cash.Proof.node q146 q72)
   have q149 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q75 q141 (Cash.Proof.both _ _ _ _ _ _ _ q143 q147 q148)
   have q150 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL b _ _ _ 1 q14) rfl
   have q151 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q10)
   have q152 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q151 rfl
   have q153 := Cash.Proof.preL d.t _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q10)
   have q154 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL b _ _ _ 1 q153) (@Eq.refl Bool true)
   let q155 := Cash.Proof.pre a 1 q10
   let q156 := Cash.Proof.leaf ⟨1, 0, 0⟩ q155
   let q157 := Cash.Proof.pre d.t 1 q10
   let q158 := Cash.Proof.pre b 1 q157
   let q159 := Cash.Proof.leaf ⟨0, 1, 0⟩ q158
   have q160 := Cash.Proof.mulL _ _ _ _ _ _ q152 q154 (@Cash.Proof.ajs ℝ q4 q156 q159)
   let q161 := Cash.Proof.leaf ⟨0, 1, 0⟩ q27
   let q162 := Cash.Proof.node q159 q156
   have q163 := Cash.Proof.mulL _ _ _ _ _ _ q150 q160 (@Cash.Proof.ajs ℝ q4 q161 q162)
   have q164 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL a _ _ _ 1 q14) rfl
   have q165 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL a _ _ _ 1 q153) rfl
   let q166 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
   let q167 := Cash.Proof.pre a 1 q157
   let q168 := Cash.Proof.leaf ⟨0, 1, 0⟩ q167
   have q169 := Cash.Proof.mulL _ _ _ _ _ _ q164 q165 (@Cash.Proof.aj ℝ q4 q166 q168)
   have q170 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q162 q161) (Cash.Proof.node q166 q168)
   have q171 := Cash.Proof.hmul _ _ _ _ _ q104 q13 (Cash.Proof.mulL _ _ _ _ _ _ q163 q169 q170)
   have q172 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q4 q27) rfl
   have q173 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q4 q158) (@Eq.refl Bool true)
   have q174 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q155) rfl
   let q175 := Cash.Proof.leaf ⟨0, 4, 0⟩ q158
   let q176 := Cash.Proof.leaf ⟨4, 0, 0⟩ q155
   have q177 := Cash.Proof.mulL _ _ _ _ _ _ q173 q174 (@Cash.Proof.aj ℝ q4 q175 q176)
   let q178 := Cash.Proof.node q175 q176
   let q179 := Cash.Proof.leaf ⟨0, 4, 0⟩ q27
   have q180 := Cash.Proof.mulL _ _ _ _ _ _ q177 q172 (@Cash.Proof.aj ℝ q4 q178 q179)
   have q181 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q4 q26) rfl
   have q182 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q4 q167) (@Eq.refl Bool true)
   let q183 := Cash.Proof.leaf ⟨0, 4, 0⟩ q26
   let q184 := Cash.Proof.leaf ⟨0, 4, 0⟩ q167
   have q185 := Cash.Proof.mulL _ _ _ _ _ _ q181 q182 (@Cash.Proof.aj ℝ q4 q183 q184)
   let q186 := Cash.Proof.node q183 q184
   have q187 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q178 q179) q186
   have q188 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q171 (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q180 q185 q187)
   have q189 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q6)
   have q190 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q189 rfl
   have q191 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q79) rfl
   have q192 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q85) rfl
   have q193 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q122) (Cash.Proof.leaf ⟨1, 0, 0⟩ q116)
   have q194 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q9 q78 q190) q23 (Cash.Proof.mulR _ _ _ _ _ _ q191 q192 q193)
   have q195 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q122) rfl
   have q196 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q116) rfl
   let q197 := Cash.Proof.leaf ⟨4, 0, 0⟩ q122
   let q198 := Cash.Proof.leaf ⟨4, 0, 0⟩ q116
   have q199 := Cash.Proof.mulL _ _ _ _ _ _ q195 q196 (@Cash.Proof.aj ℝ q4 q197 q198)
   have q200 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q194 (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q199
   let q201 := Cash.Proof.node q175 q197
   have q202 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q175 q197) (@Cash.Proof.aj ℝ q4 q201 q176)
   let q203 := Cash.Proof.node q201 q176
   have q204 := Cash.Proof.left0 _ _ _ _ _ q202 (@Cash.Proof.aj ℝ q4 q203 q179)
   have q205 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q203 q179) (Cash.Proof.node q198 q186)
   have q206 := Cash.Proof.both _ _ _ _ _ _ _ q204 (@Cash.Proof.ajs ℝ q4 q186 q198) q205
   have q207 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q188 q200 q206
   have q208 := @Cash.Proof.cLeaf ℝ q4 q81 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q209 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 d.t) q208
   have q210 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q81)
   have q211 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q209 q210
   have q212 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q10) rfl
   have q213 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q153 rfl
   let q214 := Cash.Proof.leaf ⟨0, 1, 0⟩ q157
   have q215 := Cash.Proof.mulL _ _ _ _ _ _ q212 q213 (@Cash.Proof.aj ℝ q4 q11 q214)
   have q216 := Cash.Proof.normMul _ _ _ _ _ q211 (@Cash.Proof.normAtom ℝ q4 (g d j)) q215
   have q217 := @Cash.Proof.cLeaf ℝ q4 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q218 := @Cash.Proof.cLeaf ℝ q4 q157 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q219 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
   let q220 := Cash.Proof.leaf ⟨1, 0, 0⟩ q157
   have q221 := @Cash.Proof.both ℝ _ q11 q214 q219 q220 Cash.Proof.z Cash.Proof.z Cash.Proof.z q217 q218 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q222 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q81)
   have q223 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q222 rfl
   have q224 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 d.t) (@Cash.Proof.normAtom ℝ q4 q2) q223
   let q225 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 q81)
   have q226 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q219 q225) q220
   have q227 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q225 q219) q226
   have q228 := Cash.Proof.normSub _ _ _ _ _ q224 (Cash.Proof.normNeg _ _ _ q216 q221) q227
   have q229 := Cash.Proof.preR a _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q10)
   have q230 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q229 rfl
   have q231 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q82) rfl
   let q232 := Cash.Proof.leaf ⟨0, 1, 0⟩ q155
   let q233 := Cash.Proof.leaf ⟨1, 0, 0⟩ q123
   have q234 := Cash.Proof.mulL _ _ _ _ _ _ q230 q231 (@Cash.Proof.aj ℝ q4 q232 q233)
   have q235 := Cash.Proof.preR b _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q10)
   have q236 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q235 rfl
   have q237 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q87) rfl
   let q238 := Cash.Proof.leaf ⟨0, 1, 0⟩ q61
   let q239 := Cash.Proof.leaf ⟨1, 0, 0⟩ q111
   have q240 := Cash.Proof.mulL _ _ _ _ _ _ q236 q237 (@Cash.Proof.aj ℝ q4 q238 q239)
   have q241 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q232 q233) (Cash.Proof.node q238 q239)
   have q242 := @Cash.Proof.preR ℝ _ a q157 Cash.Proof.eps q157 1 (@Cash.Proof.epsR ℝ q4 q157)
   have q243 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q242 (@Eq.refl Bool true)
   have q244 := Cash.Proof.preR b _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q157)
   have q245 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q244 rfl
   let q246 := Cash.Proof.leaf ⟨1, 0, 0⟩ q167
   let q247 := Cash.Proof.leaf ⟨1, 0, 0⟩ q158
   have q248 := Cash.Proof.mulR _ _ _ _ _ _ q243 q245 (@Cash.Proof.ajs ℝ q4 q246 q247)
   have q249 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q234 q240 q241) q248 (@Cash.Proof.both ℝ _ _ _ q247 q246 _ _ _ (@Cash.Proof.left0 ℝ _ q232 q233 q247 _ _ (@Cash.Proof.ajs ℝ _ q232 q247) (@Cash.Proof.aj ℝ _ _ q233))
     (@Cash.Proof.aj ℝ _ _ q246) (@Cash.Proof.aj ℝ _ _ _))
   have q250 := Cash.Proof.normMul _ _ _ _ _ q228 (@Cash.Proof.normAdd ℝ _ a b _ _ _ (@Cash.Proof.normAtom ℝ q4 a) (@Cash.Proof.normAtom ℝ q4 b) (@Cash.Proof.aj ℝ _ _ _)) q249
   have q251 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 a) q106
   have q252 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre b 1 Cash.Proof.eps)
   have q253 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q252) rfl
   have q254 := Cash.Proof.normMul _ _ _ _ _ q50 (@Cash.Proof.normAtom ℝ q4 b) q253
   have q255 := Cash.Proof.normAdd _ _ _ _ _ q251 q254 (@Cash.Proof.aj ℝ q4 q110 q60)
   have q256 := @Cash.Proof.cLeaf ℝ q4 q109 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q257 := @Cash.Proof.cLeaf ℝ q4 q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q258 := Cash.Proof.leaf ⟨0, 1, 0⟩ q109
   let q259 := Cash.Proof.leaf ⟨1, 0, 0⟩ q59
   have q260 := @Cash.Proof.both ℝ _ q110 q60 q258 q259 Cash.Proof.z Cash.Proof.z Cash.Proof.z q256 q257 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   let q261 := Cash.Proof.node q239 q258
   have q262 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q239 q258) (@Cash.Proof.aj ℝ q4 q238 q261)
   let q263 := Cash.Proof.node q238 q261
   let q264 := Cash.Proof.node q259 q246
   have q265 := Cash.Proof.both _ _ _ _ _ _ _ q262 (@Cash.Proof.ajs ℝ q4 q246 q259) (@Cash.Proof.aj ℝ q4 q263 q264)
   have q266 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.node q247 q232) q233) (Cash.Proof.node q263 q264)
   have q267 := Cash.Proof.normSub _ _ _ _ _ q250 (Cash.Proof.normNeg _ _ _ q255 q260) (Cash.Proof.left1 _ _ _ _ _ q265 q266)
   have q269 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q4 q61) rfl
   have q270 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q111) rfl
   have q271 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q4 q109) rfl
   let q272 := Cash.Proof.leaf ⟨4, 0, 0⟩ q111
   let q273 := Cash.Proof.leaf ⟨0, 4, 0⟩ q109
   have q274 := Cash.Proof.mulL _ _ _ _ _ _ q270 q271 (@Cash.Proof.aj ℝ q4 q272 q273)
   let q275 := Cash.Proof.leaf ⟨0, 4, 0⟩ q61
   let q276 := Cash.Proof.node q272 q273
   have q277 := Cash.Proof.mulL _ _ _ _ _ _ q269 q274 (@Cash.Proof.aj ℝ q4 q275 q276)
   have q278 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q59) rfl
   have q279 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q167) rfl
   let q280 := Cash.Proof.leaf ⟨4, 0, 0⟩ q59
   let q281 := Cash.Proof.leaf ⟨4, 0, 0⟩ q167
   have q282 := Cash.Proof.mulL _ _ _ _ _ _ q278 q279 (@Cash.Proof.aj ℝ q4 q280 q281)
   let q283 := Cash.Proof.node q275 q276
   let q284 := Cash.Proof.node q280 q281
   have q285 := Cash.Proof.mulL _ _ _ _ _ _ q277 q282 (@Cash.Proof.aj ℝ q4 q283 q284)
   have q286 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q123) rfl
   have q287 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q158) rfl
   have q288 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q4 q155) rfl
   let q289 := Cash.Proof.leaf ⟨4, 0, 0⟩ q158
   let q290 := Cash.Proof.leaf ⟨0, 4, 0⟩ q155
   have q291 := Cash.Proof.mulL _ _ _ _ _ _ q287 q288 (@Cash.Proof.aj ℝ q4 q289 q290)
   let q292 := Cash.Proof.node q289 q290
   let q293 := Cash.Proof.leaf ⟨4, 0, 0⟩ q123
   have q294 := Cash.Proof.mulL _ _ _ _ _ _ q291 q286 (@Cash.Proof.aj ℝ q4 q292 q293)
   have q295 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q292 q293) (Cash.Proof.node q283 q284)
   have q297 := @Cash.Proof.cLeaf ℝ q4 q158 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have q298 := @Cash.Proof.left0 ℝ _ q175 q197 q289 Cash.Proof.z q197 q297 (@Cash.Proof.azl ℝ q4 q197)
   have q299 := @Cash.Proof.cLeaf ℝ q4 q155 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q300 := @Cash.Proof.both ℝ _ q201 q176 q289 q290 q197 Cash.Proof.z q197 q298 q299 (@Cash.Proof.azr ℝ q4 q197)
   let q301 := Cash.Proof.node q293 q179
   have q302 := Cash.Proof.both _ _ _ _ _ _ _ q300 (@Cash.Proof.ajs ℝ q4 q179 q293) (@Cash.Proof.aj ℝ q4 q197 q301)
   let q303 := Cash.Proof.node q198 q275
   have q304 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q198 q275) (@Cash.Proof.aj ℝ q4 q303 q276)
   have q305 := @Cash.Proof.cLeaf ℝ q4 q167 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   let q306 := Cash.Proof.node q280 q183
   have q307 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q183 q280) q305 (@Cash.Proof.azr ℝ q4 q306)
   let q308 := Cash.Proof.node q303 q276
   have q309 := Cash.Proof.both _ _ _ _ _ _ _ q304 q307 (@Cash.Proof.aj ℝ q4 q308 q306)
   have q310 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q197 q301) (Cash.Proof.node q308 q306)
   have q312 := @Cash.Proof.cLeaf ℝ q4 q116 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have q313 := @Cash.Proof.cLeaf ℝ q4 q61 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q314 := @Cash.Proof.both ℝ _ q132 q71 q198 q275 Cash.Proof.z Cash.Proof.z Cash.Proof.z q312 q313 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q315 := @Cash.Proof.cLeaf ℝ q4 q111 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have q316 := @Cash.Proof.cLeaf ℝ q4 q109 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q317 := @Cash.Proof.both ℝ _ q129 q130 q272 q273 Cash.Proof.z Cash.Proof.z Cash.Proof.z q315 q316 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q318 := @Cash.Proof.both ℝ _ q144 q133 q303 q276 Cash.Proof.z Cash.Proof.z Cash.Proof.z q314 q317 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q319 := @Cash.Proof.cLeaf ℝ q4 q59 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have q320 := @Cash.Proof.right0 ℝ _ q280 q183 q72 Cash.Proof.z q183 q319 (@Cash.Proof.azl ℝ q4 q183)
   have q321 := @Cash.Proof.both ℝ _ q146 q72 q308 q306 Cash.Proof.z q183 q183 q318 q320 (@Cash.Proof.azl ℝ q4 q183)
   have q322 := @Cash.Proof.cLeaf ℝ q4 q122 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have q323 := @Cash.Proof.cLeaf ℝ q4 q123 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have q324 := @Cash.Proof.aLeaf ℝ q4 q27 (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 3, 0⟩) rfl
   let q325 := Cash.Proof.leaf ⟨0, 3, 0⟩ q27
   have q326 := Cash.Proof.both _ _ _ _ _ _ _ q323 q324 (@Cash.Proof.azl ℝ q4 q325)
   have q327 := Cash.Proof.both _ _ _ _ _ _ _ q322 q326 (@Cash.Proof.azl ℝ q4 q325)
   have q328 := Cash.Proof.both _ _ _ _ _ _ _ q327 q321 (@Cash.Proof.aj ℝ q4 q325 q183)
   have q330 := @Cash.Proof.cLeaf ℝ q4 q27 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
   have q331 := @Cash.Proof.aLeaf ℝ q4 q26 (⟨3, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 1, 0⟩) rfl
   have q332 := @Cash.Proof.both ℝ _ q33 q34 q325 q183 Cash.Proof.z q166 q166 q330 q331 (@Cash.Proof.azl ℝ q4 q166)
   have q334 := @Cash.Proof.cLeaf ℝ q4 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q336 := fun (q1 : ¬(d.t * q2 - (1 - d.t) * g d j) * (a + b) < q2 * a + -q3 * b) => have q268 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q267 (@Cash.Proof.negLT ℝ _ _ _ q1) :); have q296 := (Cash.Proof.hmul _ _ _ _ _ q268
     (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q294 q285 q295) :); have q311 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q207 q296 (Cash.Proof.both _ _ _ _ _ _ _ q302 q309 q310) :);
     have q329 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q149 q311 q328 :); have q333 := (@Cash.Proof.hadd ℝ _ Cash.Proof.Kind.gt Cash.Proof.Kind.gt (Cash.Proof.node q33 q34)
     (Cash.Proof.node q325 q183) q166 q36 q329 q332 :); have q335 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q22 q333 q334 :); (Cash.Proof.hfalse q335 :)
   exact Classical.byContradiction q336)

lemma threshold_gt (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b=r)
    (h : a ≤ d.lo r) (k j) :
    -(-d.g (k+1) * a + d.g j * b) < d.threshold k j * r := by
  subst r
  unfold lo at h
  unfold threshold
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := g d (k + 1)
   let q3 := g d j
   let q4 := g d k
   let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q7 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps))
   have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) q6 q7
   have q9 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q8 (g_pos d k)
   let q10 := Cash.Proof.pre d.eta 1 Cash.Proof.eps
   have q11 := Cash.Proof.preR a _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q10)
   have q12 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q11 rfl
   have q13 := Cash.Proof.preR b _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q10)
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q13 rfl
   have q15 := Cash.Proof.mulR _ _ _ _ _ _ q12 q14 (@Cash.Proof.aj ℝ _ _ _)
   let q16 := Cash.Proof.pre a 1 Cash.Proof.eps
   have q17 := Cash.Proof.preL d.t _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q16)
   have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
   let q19 := Cash.Proof.pre b 1 Cash.Proof.eps
   have q20 := Cash.Proof.preL d.t _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q19)
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
   have q22 := Cash.Proof.mulR _ _ _ _ _ _ q18 q21 (@Cash.Proof.aj ℝ _ _ _)
   have q23 := Cash.Proof.mulL _ _ _ _ _ _ q15 q22 (@Cash.Proof.aj ℝ _ _ _)
   have q24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _))
     (@Cash.Proof.normAdd ℝ _ a b _ _ _ (@Cash.Proof.normAtom ℝ _ a) (@Cash.Proof.normAtom ℝ _ b) (@Cash.Proof.aj ℝ _ _ _)) q23
   have q25 := @Cash.Proof.cLeaf ℝ q5 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 a) q25
   have q27 := Cash.Proof.normSub _ _ _ _ _ q24 q26 (@Cash.Proof.aj ℝ _ _ _)
   have q28 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 h
   let q29 := Cash.Proof.pre a 1 q10
   have q30 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q29)
   have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q30 rfl
   let q32 := Cash.Proof.pre b 1 q10
   have q33 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q32)
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q33 rfl
   let q35 := Cash.Proof.pre q4 1 q29
   let q36 := Cash.Proof.leaf ⟨0, 1, 0⟩ q35
   let q37 := Cash.Proof.pre q4 1 q32
   let q38 := Cash.Proof.leaf ⟨0, 1, 0⟩ q37
   have q39 := Cash.Proof.mulR _ _ _ _ _ _ q31 q34 (@Cash.Proof.ajs ℝ q5 q36 q38)
   have q40 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q16)
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR d.t _ _ _ 1 q40) rfl
   have q42 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q19)
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR d.t _ _ _ 1 q42) rfl
   let q44 := Cash.Proof.pre q4 1 q16
   let q45 := Cash.Proof.pre d.t 1 q44
   let q46 := Cash.Proof.leaf ⟨1, 0, 0⟩ q45
   let q47 := Cash.Proof.pre d.t 1 (Cash.Proof.pre q4 1 q19)
   let q48 := Cash.Proof.leaf ⟨1, 0, 0⟩ q47
   have q49 := Cash.Proof.mulR _ _ _ _ _ _ q41 q43 (@Cash.Proof.ajs ℝ q5 q46 q48)
   have q50 := Cash.Proof.mulR _ _ _ _ _ _ q39 q49 (@Cash.Proof.aj ℝ _ _ _)
   have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q40 rfl
   have q52 := Cash.Proof.mulR _ _ _ _ _ _ q50 q51 (@Cash.Proof.aj ℝ _ _ _)
   have q53 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
   have q54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 d.eta) q6 q53
   have q55 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q54 (pos d)
   have q56 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q10)
   have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
   have q58 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q19)
   have q59 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 b) q6 q58
   have q60 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q59 hb
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q4 _ _ _ 1 q13) rfl
   have q62 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q55 q9 q57) q60 q61
   have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q5 q37) (@Eq.refl Bool true)
   let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ q37
   let q65 := Cash.Proof.leaf ⟨1, 0, 3⟩ q37
   have q66 := @Cash.Proof.hmul ℝ _ Cash.Proof.Kind.ge Cash.Proof.Kind.gt q64 (Cash.Proof.leaf ⟨1, 0, 3⟩ Cash.Proof.eps) q65 q62 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 3⟩) rfl) q63
   let q67 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q68 := @Cash.Proof.cLeaf ℝ q5 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q69 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q68
   have q70 := @Cash.Proof.preR ℝ _ a q67 Cash.Proof.eps q67 1 (@Cash.Proof.epsR ℝ q5 q67)
   have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q70 (@Eq.refl Bool true)
   have q72 := Cash.Proof.normMul _ _ _ _ _ q69 (@Cash.Proof.normAtom ℝ q5 a) q71
   have q73 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q19)
   have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q73 rfl
   have q75 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ q5 b) q74
   let q76 := Cash.Proof.pre a 1 q67
   let q77 := Cash.Proof.leaf ⟨0, 1, 0⟩ q76
   let q78 := Cash.Proof.pre q3 1 q19
   let q79 := Cash.Proof.leaf ⟨1, 0, 0⟩ q78
   have q80 := Cash.Proof.normAdd _ _ _ _ _ q72 q75 (@Cash.Proof.aj ℝ q5 q77 q79)
   have q81 := @Cash.Proof.cLeaf ℝ q5 q76 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q82 := @Cash.Proof.cLeaf ℝ q5 q78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q83 := Cash.Proof.leaf ⟨1, 0, 0⟩ q76
   let q84 := Cash.Proof.leaf ⟨0, 1, 0⟩ q78
   have q85 := @Cash.Proof.both ℝ _ q77 q79 q83 q84 Cash.Proof.z Cash.Proof.z Cash.Proof.z q81 q82 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q86 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre q4 1 Cash.Proof.eps)
   have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d.t _ _ _ 1 q86) rfl
   have q88 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 d.t) (@Cash.Proof.normAtom ℝ q5 q4) q87
   let q89 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q89) rfl
   have q91 := Cash.Proof.preL d.t _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q89)
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q91 rfl
   let q93 := Cash.Proof.leaf ⟨1, 0, 0⟩ q89
   have q94 := @Cash.Proof.aj ℝ q5 q93 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre d.t 1 q89))
   have q95 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre d.t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q96 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 d.t) q95
   have q97 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre d.t 1 Cash.Proof.eps))
   have q98 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q96 q97
   have q99 := Cash.Proof.normMul _ _ _ _ _ q98 (@Cash.Proof.normAtom ℝ q5 q3) (Cash.Proof.mulL _ _ _ _ _ _ q90 q92 q94)
   have q100 := @Cash.Proof.cLeaf ℝ q5 q89 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q101 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre d.t 1 q89) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q102 := Cash.Proof.both _ _ _ _ _ _ _ q100 q101 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q103 := Cash.Proof.normSub _ _ _ _ _ q88 (Cash.Proof.normNeg _ _ _ q99 q102) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q104 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q16)
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d.t _ _ _ 1 q104) rfl
   have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d.t _ _ _ 1 q73) rfl
   let q107 := Cash.Proof.pre q3 1 q16
   let q108 := Cash.Proof.pre d.t 1 q107
   let q109 := Cash.Proof.leaf ⟨1, 0, 0⟩ q108
   let q110 := Cash.Proof.pre d.t 1 q78
   let q111 := Cash.Proof.leaf ⟨1, 0, 0⟩ q110
   have q112 := Cash.Proof.mulR _ _ _ _ _ _ q105 q106 (@Cash.Proof.aj ℝ q5 q109 q111)
   have q113 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d.t _ _ _ 1 q40) rfl
   have q114 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d.t _ _ _ 1 q42) rfl
   have q115 := Cash.Proof.mulR _ _ _ _ _ _ q113 q114 (@Cash.Proof.ajs ℝ q5 q46 q48)
   let q116 := Cash.Proof.node q48 q46
   let q117 := Cash.Proof.node q109 q111
   have q118 := Cash.Proof.mulL _ _ _ _ _ _ q115 q112 (@Cash.Proof.aj ℝ q5 q116 q117)
   have q119 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q104 rfl
   have q120 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q73 rfl
   have q121 := Cash.Proof.mulR _ _ _ _ _ _ q119 q120 (@Cash.Proof.aj ℝ _ _ q84)
   let q122 := Cash.Proof.leaf ⟨0, 1, 0⟩ q107
   have q123 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.node q122 q84) (Cash.Proof.node q116 q117)
   have q124 := Cash.Proof.normMul _ _ _ _ _ q103 (@Cash.Proof.normAdd ℝ _ a b _ _ _ (@Cash.Proof.normAtom ℝ q5 a) (@Cash.Proof.normAtom ℝ q5 b) (@Cash.Proof.aj ℝ _ _ _)) (Cash.Proof.mulL _ _ _ _ _ _ q121 q118 q123)
   have q125 := @Cash.Proof.cLeaf ℝ q5 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q126 := @Cash.Proof.cLeaf ℝ q5 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q127 := Cash.Proof.leaf ⟨0, 1, 0⟩ q47
   let q128 := Cash.Proof.leaf ⟨0, 1, 0⟩ q45
   have q129 := @Cash.Proof.both ℝ _ q48 q46 q127 q128 Cash.Proof.z Cash.Proof.z Cash.Proof.z q125 q126 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q130 := @Cash.Proof.cLeaf ℝ q5 q108 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q131 := @Cash.Proof.cLeaf ℝ q5 q110 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q132 := Cash.Proof.leaf ⟨0, 1, 0⟩ q108
   let q133 := Cash.Proof.leaf ⟨0, 1, 0⟩ q110
   have q134 := @Cash.Proof.both ℝ _ q109 q111 q132 q133 Cash.Proof.z Cash.Proof.z Cash.Proof.z q130 q131 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q135 := Cash.Proof.both _ _ _ _ _ _ _ q129 q134 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q136 := @Cash.Proof.cLeaf ℝ q5 q107 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q137 := @Cash.Proof.cLeaf ℝ q5 q78 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q138 := Cash.Proof.both _ _ _ _ _ _ _ q136 q137 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q139 := Cash.Proof.both _ _ _ _ _ _ _ q135 q138 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   let q140 := Cash.Proof.leaf ⟨1, 0, 0⟩ q107
   have q141 := Cash.Proof.right1 _ _ _ _ _ q137 (@Cash.Proof.azr ℝ q5 q140)
   have q142 := Cash.Proof.left1 _ _ _ _ _ q141 (@Cash.Proof.aj ℝ q5 q83 q140)
   let q143 := Cash.Proof.node q127 q128
   have q144 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q143 (Cash.Proof.node q132 q133)) (Cash.Proof.node q83 q140)
   have q145 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q80 q85) (Cash.Proof.normNeg _ _ _ q124 q139) (Cash.Proof.right1 _ _ _ _ _ q142 q144)
   have q148 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16)
   have q149 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 a) q6 q148
   have q150 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q149 ha
   have q151 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   have q152 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q153 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 4) q152
   have q154 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q5 q10) rfl
   have q155 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 d.eta) q153 q154
   have q156 := Eq.trans (@Cash.Rules.div_rule ℝ q5 d.eta 4) q155
   have q157 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) q56 rfl
   have q158 := Cash.Proof.normMul _ _ _ _ _ q156 (@Cash.Proof.normAtom ℝ q5 q4) q157
   have q159 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) q158 (@Cash.Proof.aj ℝ _ _ _)
   have q160 := Cash.Proof.normSub _ _ _ _ _ q159 q69 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q161 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q160 (g_upper d k)
   have q162 := @Cash.Proof.preL ℝ _ a Cash.Proof.eps q67 q67 1 (@Cash.Proof.epsL ℝ q5 q67)
   have q163 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q162 (@Eq.refl Bool true)
   have q164 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q16)
   have q165 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q164 rfl
   let q166 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
   have q167 := Cash.Proof.mulR _ _ _ _ _ _ q163 q165 (@Cash.Proof.aj ℝ q5 q77 q166)
   have q168 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q10)
   have q169 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (Cash.Proof.preR q4 _ _ _ 1 q168) rfl
   have q170 := Cash.Proof.mulR _ _ _ _ _ _ q167 q169 (@Cash.Proof.ajs ℝ _ _ _)
   have q171 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ a b _ _ _ (@Cash.Proof.normAtom ℝ q5 a) (@Cash.Proof.normAtom ℝ q5 b) (@Cash.Proof.aj ℝ _ _ _)) q6
     (@Cash.Proof.azr ℝ _ _)) hr
   have q172 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q4 _ _ _ 1 q11) rfl
   let q173 := Cash.Proof.leaf ⟨1, 0, 0⟩ q35
   have q174 := Cash.Proof.mulR _ _ _ _ _ _ q172 q61 (@Cash.Proof.ajs ℝ q5 q173 q64)
   have q175 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q55 q9 q57) q171 q174
   have q176 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 3⟩) (⟨3, 0, 3⟩) (@Cash.Proof.epsR ℝ q5 q37) rfl
   have q177 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 3⟩) (⟨3, 0, 3⟩) (@Cash.Proof.epsR ℝ q5 q35) (@Eq.refl Bool true)
   let q178 := Cash.Proof.leaf ⟨3, 0, 3⟩ q37
   let q179 := Cash.Proof.leaf ⟨3, 0, 3⟩ q35
   have q180 := Cash.Proof.mulL _ _ _ _ _ _ q176 q177 (@Cash.Proof.aj ℝ q5 q178 q179)
   have q181 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q175 (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 3⟩) rfl) q180
   have q182 := @Cash.Proof.aLeaf ℝ q5 q35 (⟨1, 0, 3⟩) (⟨3, 0, 3⟩) (⟨1, 0, 0⟩) rfl
   let q183 := Cash.Proof.node q178 q173
   have q184 := @Cash.Proof.right1 ℝ _ q178 q179 (Cash.Proof.leaf ⟨1, 0, 3⟩ q35) q173 q183 q182 (@Cash.Proof.aj ℝ q5 q178 q173)
   let q185 := Cash.Proof.node q77 q166
   have q186 := Cash.Proof.left0 _ _ _ _ _ q184 (@Cash.Proof.aj ℝ q5 q183 q185)
   have q187 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q150 q161 q170) q181 q186
   have q188 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q6 (@Cash.Proof.azr ℝ q5 q93)
   have q189 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q188 (g_pos d j)
   have q190 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q29)
   have q191 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q190 rfl
   have q192 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q32)
   have q193 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q192 rfl
   let q194 := Cash.Proof.pre q3 1 q29
   let q195 := Cash.Proof.leaf ⟨0, 1, 0⟩ q194
   let q196 := Cash.Proof.pre q3 1 q32
   let q197 := Cash.Proof.leaf ⟨0, 1, 0⟩ q196
   have q198 := Cash.Proof.mulR _ _ _ _ _ _ q191 q193 (@Cash.Proof.aj ℝ q5 q195 q197)
   have q199 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR d.t _ _ _ 1 q104) rfl
   have q200 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR d.t _ _ _ 1 q73) rfl
   have q201 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d.t 1 q16)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d.t 1 q19)) q93 q109 q111 q117 q199 q200 (@Cash.Proof.aj ℝ q5 q109 q111)
   have q202 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.node q195 q197) q117
   have q203 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q104 rfl
   have q204 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q198 q201 q202) q203 (@Cash.Proof.aj ℝ _ _ q122)
   have q205 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q10)
   have q206 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q205 rfl
   have q207 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q11) rfl
   have q208 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q13) rfl
   let q209 := Cash.Proof.leaf ⟨1, 0, 0⟩ q194
   let q210 := Cash.Proof.leaf ⟨1, 0, 0⟩ q196
   have q211 := Cash.Proof.mulR _ _ _ _ _ _ q207 q208 (@Cash.Proof.aj ℝ q5 q209 q210)
   have q212 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q55 q189 q206) q171 q211
   have q213 := @Cash.Proof.cLeaf ℝ q5 q194 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q214 := @Cash.Proof.cLeaf ℝ q5 q196 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q215 := @Cash.Proof.both ℝ _ q195 q197 q209 q210 Cash.Proof.z Cash.Proof.z Cash.Proof.z q213 q214 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q216 := @Cash.Proof.left1 ℝ _ q117 (Cash.Proof.node q195 q197) (Cash.Proof.node q209 q210) Cash.Proof.z q117 q215 (@Cash.Proof.azr ℝ q5 q117)
   have q217 := Cash.Proof.left0 _ _ _ _ _ q216 (@Cash.Proof.aj ℝ q5 q117 q122)
   have q218 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q189 q28 q204) q212 q217
   have q219 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q187 q218 (@Cash.Proof.both ℝ _ q183 q185 q117 q122 _ _ _ (@Cash.Proof.aj ℝ _ q183 q117) (@Cash.Proof.aj ℝ _ q185 q122) (@Cash.Proof.aj ℝ _ _ _))
   have q220 := @Cash.Proof.cLeaf ℝ q5 q108 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q221 := @Cash.Proof.cLeaf ℝ q5 q110 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q222 := @Cash.Proof.both ℝ _ q132 q133 q109 q111 Cash.Proof.z Cash.Proof.z Cash.Proof.z q220 q221 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q223 := @Cash.Proof.aLeaf ℝ q5 q37 (⟨1, 0, 3⟩) (⟨3, 0, 3⟩) (⟨1, 0, 0⟩) rfl
   let q224 := Cash.Proof.node q64 q173
   have q225 := @Cash.Proof.right0 ℝ _ q178 q173 q65 q64 q224 q223 (@Cash.Proof.aj ℝ q5 q64 q173)
   have q226 := Cash.Proof.left0 _ _ _ _ _ q225 (@Cash.Proof.aj ℝ q5 q224 q143)
   let q227 := Cash.Proof.node q224 q143
   have q228 := Cash.Proof.both _ _ _ _ _ _ _ q226 q222 (@Cash.Proof.azr ℝ q5 q227)
   have q229 := @Cash.Proof.cLeaf ℝ q5 q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q230 := @Cash.Proof.right0 ℝ _ q77 q166 q83 Cash.Proof.z q166 q229 (@Cash.Proof.azl ℝ q5 q166)
   have q231 := @Cash.Proof.cLeaf ℝ q5 q107 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q232 := @Cash.Proof.both ℝ _ q83 q140 q185 q122 q166 Cash.Proof.z q166 q230 q231 (@Cash.Proof.azr ℝ q5 q166)
   have q233 := @Cash.Proof.both ℝ _ (Cash.Proof.node (Cash.Proof.node q65 q143) (Cash.Proof.node q132 q133)) (Cash.Proof.node q83 q140) (Cash.Proof.node q183 q117) (Cash.Proof.node q185 q122) q227 q166 (Cash.Proof.node q227 q166) q228 q232
     (@Cash.Proof.aj ℝ q5 q227 q166)
   have q235 := @Cash.Proof.cLeaf ℝ q5 q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q236 := @Cash.Proof.cLeaf ℝ q5 q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q237 := @Cash.Proof.cLeaf ℝ q5 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q238 := @Cash.Proof.both ℝ _ q38 q36 q64 q173 Cash.Proof.z Cash.Proof.z Cash.Proof.z q236 q237 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q239 := @Cash.Proof.both ℝ _ (Cash.Proof.node q38 q36) q116 q224 q143 Cash.Proof.z Cash.Proof.z Cash.Proof.z q238 q129 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q240 := Cash.Proof.both _ _ _ _ _ _ _ q239 q235 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q242 := fun (q1 : ¬-(-q2 * a + q3 * b) < (d.t * q4 - (1 - d.t) * q3) * (a + b)) => have q146 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q145 (@Cash.Proof.negLT ℝ _ _ _ q1) :);
     have q147 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q66 q146 (@Cash.Proof.right0 ℝ _ _ _ q65 _ _ (@Cash.Proof.right0 ℝ _ q143 _ q65 _ _ (@Cash.Proof.aj ℝ _ q65 q143) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
     have q234 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q147 q219 q233 :); have q241 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q9 q28 q52) q234 q240 :);
     (Cash.Proof.hfalse q241 :)
   exact Classical.byContradiction q242)

def north := (Line.base spindle).turn
def south (u : Bool) := (north u).away
def line (u : Bool) := (north u).meet

@[simp] lemma axis_north (u) : (north u).axis = spindle := by simp [north]
@[simp] lemma axis_south (u v) : (south u v).axis = spindle := by simp [south]
@[simp] lemma axis_line (u v) : (line u v).axis = spindle := by simp [line]

def board (N : ℕ) := Finset.Ico (-(N:ℤ)) (N:ℤ)

lemma board_mono : Monotone board :=
  fun _ _ h => Finset.Ico_subset_Ico (by omega) (by omega)

variable {K : Type} [Field K]

section
variable (R : Stage K)

def partX (u v : Bool) (k : ℤ) (x : R.A) :=
  R.box (line u v) (d.g k) (d.g (k+1)) (R.high (north u) 0 x)

def partY (u v : Bool) (j : ℤ) (y : R.A) :=
  R.box (-line u v) (d.g j) (d.g (j+1)) (R.high (south u v) 0 y)

def gate (u v : Bool) (k j : ℤ) (x y : R.A) :=
  R.high (line u v) (d.threshold k j) (x*y)

def geo (N : ℕ) (x y : R.A) :=
  ∑ u, ∑ v, ∑ k ∈ board N, ∑ j ∈ board N,
    d.gate R u v k j (d.partX R u v k x) (d.partY R u v j y)

lemma partX_blade (u v k) : R.Blade (d.partX R u v k) :=
  (blade_box (axis_line u v) _ _).comp (.high (axis_north u) _)

lemma partY_blade (u v j) : R.Blade (d.partY R u v j) :=
  (blade_box (l := -line u v) (by simp) _ _).comp (.high (axis_south u v) _)

lemma gate_form (u v k j) : R.Form (d.gate R u v k j) :=
  Form.mul.post (.high (axis_line _ _) _)


lemma geo_form (N) : R.Form (d.geo R N) :=
  Form.sum (fun _ => Form.sum (fun _ => Form.sum (fun _ => Form.sum (fun _ =>
    (d.gate_form ..).pre (d.partX_blade ..) (d.partY_blade ..)) _) _) _) _

end

variable {R : Stage K}

/-- Bilinear kernel. On a single output slice we use horizontal
overrides outside a buffer (in horizontal coordinate of the first
argument). Inside the buffer we scan finite slope boxes. -/
def select (N : ℕ) (p : R.Point) (x y : R.A) :=
  p.e (
    R.above (d.hi p.r) x * y
    + d.geo R N (R.above (d.lo p.r) x - R.above (d.hi p.r) x) y)

variable (N : ℕ) (p : R.Point) {x : R.A}

lemma form : R.Form (d.select N p) := by
  have l := Blade.above (R := R) (d.lo_pos p.pos).ne'
  have h := Blade.above (R := R) (d.hi_pos p.pos).ne'
  exact ((Form.mul.pre h .id).plus ((d.geo_form R N).pre (l.minus h) .id)).post (.slice p.i)

lemma rate (x y) : R.Rate p.r (d.select N p x y) := p.loc _

lemma top (h : R.Gt (d.hi p.r) x) (y : R.A) : d.select N p x y = p.e (x*y) := by
  have l := (h.ge (d.hi_pos p.pos).ne').gt (d.sep p.pos)
  rw [select,l.above_eq (d.lo_pos p.pos).ne',h.above_eq (d.hi_pos p.pos).ne', sub_self,
    (d.geo_form R N).zero1,add_zero]


lemma bottom (h : R.Lt (d.lo p.r) x) (y : R.A) : d.select N p x y = 0 := by
  have g := (h.le (d.lo_pos p.pos).ne').lt (d.sep p.pos)
  rw [select,h.above_zero (d.lo_pos p.pos).ne',g.above_zero (d.hi_pos p.pos).ne', sub_self,
    (d.geo_form R N).zero1,zero_mul,add_zero,map_zero]

lemma middle (l : R.Gt (d.lo p.r) x) (h : R.Lt (d.hi p.r) x) (y : R.A) :
    d.select N p x y = p.e (d.geo R N x y) := by
  rw [select,l.above_eq (d.lo_pos p.pos).ne',h.above_zero (d.hi_pos p.pos).ne',sub_zero,
    zero_mul,zero_add]

lemma raw (hx : R.Rate a x) (h : d.hi p.r < a) (y) : d.select N p x y = p.e (x*y) :=
  d.top N p (hx.ge.gt h) y

lemma zero (hx : R.Rate a x) (h : a < d.lo p.r) (y) : d.select N p x y = 0 :=
  d.bottom N p (hx.le.lt h) y

private lemma side {i : R.I} {c : ℝ} (hi : R.At i a) (hc : c ≠ 0) (z : R.A) :
    (a ≤ c ∧ R.Lt c (R.slice i z)) ∨ (c ≤ a ∧ R.Gt c (R.slice i z)) := by
  rcases lt_trichotomy a c with h|rfl|h
  · exact .inl ⟨h.le,(hi.le z).lt h⟩
  · exact (R.decides i a hc).imp
      (fun g => ⟨le_rfl,fun _ => (g z).eq⟩) (fun g => ⟨le_rfl,fun _ => (g z).eq⟩)
  · exact .inr ⟨h.le,(hi.ge z).gt h⟩

lemma cases_slice {i : R.I} (hi : R.At i a) (x y) :
    (d.hi p.r ≤ a ∧ d.select N p (R.slice i x) y = p.e (R.slice i x * y)) ∨
    (a ≤ d.lo p.r ∧ d.select N p (R.slice i x) y = 0) ∨
    (d.lo p.r ≤ a ∧ a ≤ d.hi p.r ∧
      d.select N p (R.slice i x) y = p.e (d.geo R N (R.slice i x) y)) := by
  rcases side hi (d.lo_pos p.pos).ne' x with ⟨ha,h⟩|⟨ha,h⟩
  · exact .inr (.inl ⟨ha,d.bottom N p h y⟩)
  rcases side hi (d.hi_pos p.pos).ne' x with ⟨ha',g⟩|⟨ha',g⟩
  · exact .inr (.inr ⟨ha,ha',d.middle N p h g y⟩)
  · exact .inl ⟨ha',d.top N p g y⟩

lemma double {x y : R.A} (hx : R.Pos x) (hy : R.Pos y) :
    R.Double p.r (fun i j => d.select N p (R.slice i x) (R.slice j y))
      (d.select N p x y) :=
  (d.form N p).double (d.rate N p) hx hy

lemma unit (hx : R.Pos x) : d.select N p x 1 = p.e x := by
  apply Eq.trans (b := p.e (x*1)) _ (by rw [mul_one])
  refine (d.double N p hx R.rate_one.ge).eq_of
    ((Form.mul.post (.slice p.i)).double (fun _ _ => p.loc _) hx R.rate_one.ge) ?_
  intro i j a b h
  change d.select _ _ _ _ = p.e (R.slice i x * R.slice j 1)
  by_cases hz : R.slice j 1 = 0
  · rw [hz,(d.form N p).zero2,mul_zero,map_zero]
  · have e := (h.right 1).unique (R.rate_one.slice j) hz
    exact d.raw N p (h.left x) (by (set_option backward.isDefEq.respectTransparency false in
                                    rename_i qi1
                                    let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                    let q3 := Cash.Proof.pre b 1 Cash.Proof.eps
                                    have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q4
                                    have q6 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                                    have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q5 q6
                                    let q8 := Cash.Proof.pre a 1 Cash.Proof.eps
                                    have q9 := @Cash.Proof.cLeaf ℝ q2 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q10 := Cash.Proof.both _ _ _ _ _ _ _ q4 q9 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                    have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ a b _ _ _ (@Cash.Proof.normAtom ℝ _ a) (@Cash.Proof.normAtom ℝ q2 b) (@Cash.Proof.ajs ℝ _ _ _)) q10
                                    let q12 := Cash.Proof.pre p.r 1 Cash.Proof.eps
                                    let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                    have q14 := @Cash.Proof.ajs ℝ q2 q13 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
                                    have q15 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q3) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) q13)
                                    have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 p.r) q11 (Cash.Proof.right1 _ _ _ _ _ q14 q15)
                                    have q17 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q16 (Join.eq h)
                                    have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q3) rfl
                                    have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q8) rfl
                                    have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q12) rfl
                                    have q21 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
                                    have q22 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ q12))
                                    have q23 := Cash.Proof.mulL _ _ _ _ _ _ q18 (Cash.Proof.mulL _ _ _ _ _ _ q19 q20 q21) q22
                                    have q24 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (hi d p.r) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (hi d p.r)) q24
                                    have q26 := @Cash.Proof.ajs ℝ q2 q13 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hi d p.r) 1 Cash.Proof.eps))
                                    have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 p.r) q25 q26
                                    have q28 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q27 (room d (@Point.pos K qi1 R p))
                                    have q29 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q17 q23) q28 (@Cash.Proof.both ℝ _ _ _ _ q13 _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.left1 ℝ _ _ _ q13 _ _
                                      (@Cash.Proof.cLeaf ℝ _ q12 _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                    have q32 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q34 := fun (q1 : ¬hi d p.r < a) => have q30 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ a _ _ _ (@Cash.Proof.normAtom ℝ q2 (hi d p.r)) (@Cash.Proof.normNeg ℝ _ a _ _
                                      (@Cash.Proof.normAtom ℝ _ a) q9) (@Cash.Proof.aj ℝ _ _ _)) (Cash.Proof.negLT _ _ _ q1) :); have q31 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q29 q30 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                      (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) q9 (@Cash.Proof.azr ℝ _ _)) :); have q33 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                                      (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q7 e) q31 q32 :); (Cash.Proof.hfalse q33 :)
                                    exact Classical.byContradiction q34)) _

/-- Realization property. -/
def Cuts (x y z : R.A) :=
  ∀ᶠ n in atTop, ∀ p : R.Point, p.e z = d.select n p x y

end Knife
end OAI.NumberTheory.RankCircuits.Sharp
