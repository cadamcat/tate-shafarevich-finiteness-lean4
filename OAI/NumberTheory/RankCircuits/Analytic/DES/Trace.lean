-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Place.API
public import OAI.NumberTheory.RankCircuits.Analytic.DES.Wave
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.PNT

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Zeta DirSeries Tally

lemma exp_y (q : PP) : exp q.y = (q.p.val : ℝ)^q.k := by
  rw [PP.y,PNT.logp,exp_nat_mul, exp_log (by exact_mod_cast q.p.property.pos)]

variable (K : Type) [Field K] [NumberField K]

lemma ell_logs (A : Band) : A.ell = log (u A) - log (v A) := by
  rw [Band.ell,u,v,log_inv,log_inv,log_div A.pos'.ne' A.pos.ne']
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := log A.b - log A.a
   let q3 := -log A.a - -log A.b
   let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q6 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log A.a) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log A.a)) q6
   have q8 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log A.b) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) q8
   have q10 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log A.a) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log A.b) 1 Cash.Proof.eps))
   have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (log A.b)) q7 (@Cash.Proof.ajs ℝ _ _ _)
   have q12 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log A.a) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q13 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log A.b) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q14 := Cash.Proof.both _ _ _ _ _ _ _ q12 q13 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normSub _ q5 _ _ _ _ _ q7 q9 q10) (Cash.Proof.normNeg _ _ _ q11 q14) q14
   have q16 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ q15 q4
   have q19 := fun (q17 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q2 q3 _ _ _ q11 (@Cash.Proof.normNeg ℝ _ q3 _ _ (@Cash.Proof.normSub _ q5 _ _ _ _ _ q7 q9 q10) q14) q14) q17
   have q21 := @Cash.Proof.mzl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q22 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q5) q21
   have q24 := fun (q20 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q23 := (Cash.Proof.hadd _ _ _ _ _ q20 q22 (@Cash.Proof.azl ℝ q5 Cash.Proof.z) :); (Cash.Proof.hfalse q23 :)
   have q27 := fun (q1 : ¬q2 = q3) => have q25 := (Or.resolve_left (Or.imp q16 q19 (Cash.Proof.neCases _ _ _ q1)) q24 :); have q26 := (Cash.Proof.hadd _ _ _ _ _ q25 (@Cash.Proof.hz ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z) :);
     (Cash.Proof.hfalse q26 :)
   exact Classical.byContradiction q27)

omit [NumberField K] in
lemma ramps_zero {x : ℝ} (hx : 1/2 ≤ x) : ramps K x = 0 := by
  rw [ramps]
  refine (tsum_congr (g := fun _ => (0:ℝ)) ?_).trans tsum_zero
  · intro q
    have h : (2 : ℝ) ≤ q.p.val := by exact_mod_cast q.p.property.two_le
    have h' := pow_le_pow_right₀ ((by (set_option backward.isDefEq.respectTransparency false in
                                       let qq2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                       have qq3 := @Cash.Proof.normAtom ℝ qq2 (Nat.cast (PP.p q).val)
                                       have qq4 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (Nat.cast (PP.p q).val) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have qq5 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast (PP.p q).val) 1 Cash.Proof.eps))
                                       have qq6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq2) (Cash.Proof.normNeg _ _ _ qq3 qq4) qq5
                                       have qq8 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                       have qq9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq2 2) qq8
                                       have qq10 := Cash.Proof.normSub _ _ _ _ _ qq3 qq9 (@Cash.Proof.ajs ℝ _ _ _)
                                       have qq11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq10 h
                                       have qq12 := @Cash.Proof.aLeaf ℝ qq2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have qq13 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast (PP.p q).val) 1 Cash.Proof.eps))
                                       have qq14 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ qq2 (⟨1, 0, 0⟩) rfl) qq11 (Cash.Proof.right0 _ _ _ _ _ qq12 qq13)
                                       have qq16 := fun (qq1 : @Not (@LE.le ℝ _ 1 (Nat.cast (PP.p q).val))) => have qq7 := (@Cash.Proof.certify _ qq2 Cash.Proof.Kind.gt _ _ _ qq6 (Cash.Proof.negLE _ _ _ qq1) :);
                                         have qq15 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq7 qq14 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :);
                                         (Cash.Proof.hfalse qq15 :)
                                       exact Classical.byContradiction qq16)) : 1 ≤ (q.p.val:ℝ)) (show 1 ≤ q.k from q.k_pos)
    rw [exp_neg, exp_y, max_eq_right (by (set_option backward.isDefEq.respectTransparency false in
                                          let qq2 : ℝ := Nat.cast (PP.p q).val ^ PP.k q
                                          let qq3 := qq2⁻¹
                                          let qq4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                          let qq5 : ℝ := Cash.Proof.pre (Nat.cast (PP.p q).val) 1 Cash.Proof.eps
                                          have qq6 := @Cash.Proof.cLeaf ℝ qq4 qq5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have qq7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normPowOne ℝ _ _ _ (@Cash.Proof.normAtom ℝ _ _)) qq6
                                          let qq8 := Cash.Proof.pre qq2 1 Cash.Proof.eps
                                          let qq9 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq8
                                          have qq10 := @Cash.Proof.aj ℝ qq4 qq9 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq5)
                                          have qq11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) qq7 qq10
                                          have qq12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq11 h'
                                          have qq13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                                          have qq14 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 1⟩) rfl) qq13
                                          have qq15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                          have qq16 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                                          have qq17 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ qq4 2) qq16
                                          have qq18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ qq4) qq17 qq13
                                          have qq19 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                          have qq20 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ qq4 1 2) qq18) qq19
                                          let qq21 := Cash.Proof.pre x 1 Cash.Proof.eps
                                          let qq22 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq21
                                          have qq23 := @Cash.Proof.ajs ℝ qq4 qq22 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps)
                                          have qq24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 x) qq20 qq23
                                          have qq25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq24 hx
                                          have qq26 := Cash.Proof.right0 _ _ _ _ _ qq19 (@Cash.Proof.azl ℝ qq4 qq22)
                                          have qq27 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq14 qq25 qq26
                                          have qq28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq4) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                          have qq29 := @Cash.Proof.cLeaf ℝ qq4 qq21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have qq30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 x) qq29
                                          have qq31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq3) qq30 (@Cash.Proof.ajs ℝ _ _ _)
                                          let qq32 := Cash.Proof.pre qq3 1 Cash.Proof.eps
                                          have qq33 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq21) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq32))
                                          have qq36 := @Cash.Proof.preL ℝ _ qq2 Cash.Proof.eps qq32 qq32 1 (@Cash.Proof.epsL ℝ qq4 qq32)
                                          have qq37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq36 (@Eq.refl Bool true)
                                          have qq38 := Cash.Proof.preR qq3 _ _ _ 1 (@Cash.Proof.epsR ℝ qq4 qq5)
                                          have qq39 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq38 rfl
                                          let qq40 := Cash.Proof.pre qq2 1 qq32
                                          let qq41 := Cash.Proof.pre qq3 1 qq5
                                          have qq42 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq40) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq41)
                                          have qq44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                                          have qq45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq21) rfl
                                          let qq46 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq21
                                          have qq47 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq46
                                          have qq48 := Cash.Proof.hmul _ _ _ _ _ qq25 (@Cash.Proof.hpos ℝ qq4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq44 qq45 qq47)
                                          have qq49 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq21) rfl
                                          have qq50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq32) (@Eq.refl Bool true)
                                          let qq51 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq21
                                          have qq52 := @Cash.Proof.aj ℝ qq4 qq51 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq32)
                                          have qq55 := @Cash.Proof.normAtom ℝ qq4 (Nat.cast (PP.p q).val)
                                          have qq56 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                          have qq57 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq4 2) qq56
                                          have qq58 := Cash.Proof.normSub _ _ _ _ _ qq55 qq57 (@Cash.Proof.ajs ℝ _ _ _)
                                          have qq59 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq58 h
                                          have qq60 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                                          have qq61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq5) rfl
                                          have qq62 := Cash.Proof.mulL _ _ _ _ _ _ qq60 qq61 (@Cash.Proof.aj ℝ _ _ _)
                                          have qq63 := Cash.Proof.hmul _ _ _ _ _ qq59 (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 1⟩) rfl) qq62
                                          have qq64 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq21) rfl
                                          have qq65 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq32) rfl
                                          let qq66 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq32
                                          have qq67 := Cash.Proof.mulR _ _ _ _ _ _ qq64 qq65 (@Cash.Proof.aj ℝ qq4 qq22 qq66)
                                          have qq68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) qq38 rfl
                                          have qq69 := Cash.Proof.preR x _ _ _ 1 (@Cash.Proof.epsR ℝ qq4 qq5)
                                          have qq70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) qq69 rfl
                                          let qq71 := Cash.Proof.pre x 1 qq5
                                          let qq72 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq71
                                          let qq73 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq41
                                          have qq74 := Cash.Proof.mulR _ _ _ _ _ _ qq70 qq68 (@Cash.Proof.ajs ℝ qq4 qq72 qq73)
                                          have qq75 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.node qq22 qq66) (Cash.Proof.node qq73 qq72)
                                          have qq77 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq32) rfl
                                          let qq78 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq32
                                          have qq79 := Cash.Proof.mulL _ _ _ _ _ _ qq45 qq77 (@Cash.Proof.aj ℝ qq4 qq46 qq78)
                                          have qq80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq41) (@Eq.refl Bool true)
                                          have qq81 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq71) (@Eq.refl Bool true)
                                          let qq82 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq41
                                          let qq83 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq71
                                          have qq84 := Cash.Proof.mulL _ _ _ _ _ _ qq80 qq81 (@Cash.Proof.aj ℝ qq4 qq82 qq83)
                                          have qq85 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.node qq46 qq78) (Cash.Proof.node qq82 qq83)
                                          have qq88 := @Cash.Proof.cLeaf ℝ qq4 qq8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          let qq89 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq8
                                          have qq90 := @Cash.Proof.normNeg ℝ _ qq2 qq9 qq89 (@Cash.Proof.normAtom ℝ qq4 qq2) qq88
                                          have qq91 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq4) qq90 (@Cash.Proof.azl ℝ qq4 qq89)
                                          have qq93 := fun (qq87 : qq2 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq91 qq87
                                          have qq95 := @Cash.Proof.cLeaf ℝ qq4 qq40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have qq96 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) (@Cash.Proof.invOther ℝ _ qq2 qq2 qq9 _ (@Cash.Proof.normAtom ℝ qq4 qq2) (@Cash.Proof.normAtom ℝ qq4 qq2)
                                            (@Cash.Proof.normAtom ℝ qq4 qq3)) qq37
                                          let qq97 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq40
                                          have qq98 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq97
                                          have qq99 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq4) (Cash.Proof.normNeg _ _ _ qq96 qq95) qq98
                                          have qq101 := fun (qq94 : qq2 * qq2⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq99 qq94
                                          have qq102 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq4 qq2))
                                          have qq104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                                          have qq105 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq4 (⟨2, 0, 0⟩) rfl) qq104
                                          have qq106 := Cash.Proof.hadd _ _ _ _ _ qq12 qq59 (@Cash.Proof.right1 ℝ _ _ _ _ qq9 _ (@Cash.Proof.left1 ℝ _ qq9 _ _ _ qq9 (@Cash.Proof.cLeaf ℝ _ qq5 _ _ (@Eq.refl Bool true))
                                            (@Cash.Proof.azr ℝ _ qq9)) (@Cash.Proof.aj ℝ _ _ qq9))
                                          have qq107 := Cash.Proof.right0 _ _ _ _ _ qq56 (@Cash.Proof.azl ℝ qq4 qq9)
                                          have qq108 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq105 qq106 qq107
                                          have qq109 := @Cash.Proof.cLeaf ℝ qq4 qq8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have qq111 := fun (qq103 : Cash.Proof.Holds Cash.Proof.Kind.eq qq89) => have qq110 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq103 qq108 qq109 :); (Cash.Proof.hfalse qq110 :)
                                          have qq112 := Or.resolve_left (Or.imp qq93 qq101 (And.right (And.right qq102))) qq111
                                          have qq114 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL ℝ qq4 qq5) rfl
                                          have qq115 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq5)
                                          have qq116 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq115 rfl
                                          let qq117 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq5
                                          let qq118 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq71
                                          have qq119 := Cash.Proof.mulL _ _ _ _ _ _ qq114 qq116 (@Cash.Proof.ajs ℝ qq4 qq117 qq118)
                                          have qq120 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                                          have qq121 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq21) rfl
                                          have qq122 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq51
                                          have qq123 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq51) (Cash.Proof.node qq118 qq117)
                                          have qq124 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq120 qq121 qq122) qq119 qq123
                                          have qq125 := Cash.Proof.hmul Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq48 qq63 qq124
                                          have qq126 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq125 qq63 (@Cash.Proof.both ℝ _ _ _ _ _ qq51 qq118 _ (@Cash.Proof.left0 ℝ _ _ qq51 _ _ qq51 (@Cash.Proof.cLeaf ℝ _ _ _ _
                                            (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ qq51)) (@Cash.Proof.left1 ℝ _ qq118 qq117 _ _ qq118 (@Cash.Proof.cLeaf ℝ _ qq5 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ qq118))
                                            (@Cash.Proof.aj ℝ _ qq51 qq118))
                                          have qq127 := @Cash.Proof.cLeaf ℝ qq4 qq21 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                          have qq128 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                          have qq129 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq78
                                          let qq130 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq78
                                          have qq131 := @Cash.Proof.left0 ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq46) qq78 qq51 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq130
                                            (Cash.Proof.left1 _ _ _ _ _ qq127 qq128) qq129
                                          have qq132 := @Cash.Proof.cLeaf ℝ qq4 qq71 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          let qq133 := Cash.Proof.node qq82 qq97
                                          have qq134 := Cash.Proof.left1 _ _ _ _ _ qq132 (@Cash.Proof.azr ℝ qq4 qq133)
                                          have qq135 := Cash.Proof.both _ _ _ _ _ _ _ qq131 qq134 (@Cash.Proof.aj ℝ qq4 qq130 qq133)
                                          have qq139 := fun (qq1 : ¬qq3 - x ≤ 0) => have qq34 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq31 qq28 qq33) (@Cash.Proof.negLE ℝ _ _ _ qq1) :);
                                            have qq35 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq27 qq34 (@Cash.Proof.right0 ℝ _ _ _ qq22 _ _ qq29 (@Cash.Proof.azl ℝ _ _)) :);
                                            have qq43 := (Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ qq12 qq35 (Cash.Proof.mulL _ _ _ _ _ _ qq37 qq39 qq42) :); have qq53 := (Cash.Proof.hmul _ _ _ _ _ qq34 (@Cash.Proof.hpos ℝ qq4
                                            (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq49 qq50 qq52) :); have qq54 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq48 qq53 (@Cash.Proof.right0 ℝ _ qq51 _ _ _ _
                                            (@Cash.Proof.left1 ℝ _ _ qq46 qq51 _ _ (@Cash.Proof.cLeaf ℝ _ qq21 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                            have qq76 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ qq63 qq34 (Cash.Proof.mulL _ _ _ _ _ _ qq67 qq74 qq75) :); have qq86 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ qq76
                                            (@Cash.Proof.hpos ℝ qq4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq79 qq84 qq85) :); have qq113 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq86 qq112
                                            (@Cash.Proof.both ℝ _ _ _ _ qq97 _ _ _ (@Cash.Proof.left0 ℝ _ qq46 qq78 _ _ _ (@Cash.Proof.ajs ℝ _ qq46 _) (@Cash.Proof.aj ℝ _ _ qq78)) (@Cash.Proof.left0 ℝ _ qq82 qq83 qq97 _ _
                                            (@Cash.Proof.aj ℝ _ qq82 qq97) (@Cash.Proof.aj ℝ _ _ qq83)) (@Cash.Proof.aj ℝ _ _ _)) :); have qq136 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq113 qq126 qq135 :);
                                            have qq137 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq54 qq136 (@Cash.Proof.right0 ℝ _ qq130 qq133 _ _ qq133 (@Cash.Proof.both ℝ _ _ _ _ qq78 _ _ _
                                            (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ qq32 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ qq133)) :);
                                            have qq138 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq43 qq137 (@Cash.Proof.both ℝ _ _ _ qq82 qq97 _ _ _ (@Cash.Proof.cLeaf ℝ _ qq41 _ _ (@Eq.refl Bool true)) qq95
                                            (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) :); (Cash.Proof.hfalse qq138 :)
                                          exact Classical.byContradiction qq139)), mul_zero]

lemma mu_eq (A : Band) : A.mu = u A - v A := rfl

lemma arch_edge (A : Band) :
    u A * arch 1 (v A / u A) = -2 * A.edge := by
  have hp := up A
  rw [arch_one ⟨div_nonneg (vp A).le hp.le,(div_lt_one hp).mpr (vu A)⟩,
    show 1 - v A / u A = A.mu / u A by (set_option backward.isDefEq.respectTransparency false in
                                        let q2 := 1 - v A / u A
                                        let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                        let q5 := Cash.Proof.pre (Band.mu A) 1 Cash.Proof.eps
                                        have q6 := Cash.Proof.preR ((u A)⁻¹) _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q5)
                                        have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
                                        have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Band.mu A)) (@Cash.Proof.normAtom ℝ q4 ((u A)⁻¹)) q7
                                        have q9 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (Band.mu A) (u A)) q8
                                        let q10 := Cash.Proof.pre (u A)⁻¹ 1 Cash.Proof.eps
                                        have q11 := Cash.Proof.preL (v A) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q10)
                                        have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
                                        have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (v A)) (@Cash.Proof.normAtom ℝ q4 ((u A)⁻¹)) q12
                                        have q14 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (v A) (u A)) q13
                                        let q15 := Cash.Proof.pre (v A) 1 q10
                                        have q16 := @Cash.Proof.cLeaf ℝ q4 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (Cash.Proof.normNeg _ _ _ q14 q16) (@Cash.Proof.aj ℝ _ _ _)
                                        have q18 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q19 := @Cash.Proof.cLeaf ℝ q4 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        let q20 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
                                        let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
                                        have q22 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q20 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q21 Cash.Proof.z Cash.Proof.z Cash.Proof.z q18 q19
                                          (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q23 := Cash.Proof.normSub _ _ _ _ _ q9 (Cash.Proof.normNeg _ _ _ q17 q22) (@Cash.Proof.right1 ℝ _ _ q21 _ _ _ (@Cash.Proof.aj ℝ _ _ q21) (@Cash.Proof.aj ℝ _ _ _))
                                        have q24 := fun (q3 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 (Band.mu A / u A)) => Cash.Proof.certify _ _ _ _ q23 q3
                                        let q26 := Cash.Proof.pre (u A)⁻¹ 1 q5
                                        have q27 := @Cash.Proof.cLeaf ℝ q4 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        let q28 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
                                        have q29 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q28 q20)
                                        have q30 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q20 q28) q29
                                        have q31 := Cash.Proof.normSub _ _ _ _ _ q17 (Cash.Proof.normNeg _ _ _ q9 q27) q30
                                        have q32 := fun (q25 : Cash.Proof.cmp Cash.Proof.Kind.gt (Band.mu A / u A) q2) => Cash.Proof.certify _ _ _ _ q31 q25
                                        let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ q26
                                        let q35 := Cash.Proof.node q34 q21
                                        let q37 := Cash.Proof.pre (u A) 1 Cash.Proof.eps
                                        have q38 := @Cash.Proof.cLeaf ℝ q4 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (u A)) q38
                                        have q40 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q37)
                                        have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q39 q40
                                        have q43 := fun (q36 : u A = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q41 q36
                                        have q45 := Cash.Proof.preL (u A) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q10)
                                        have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
                                        have q47 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (u A)) (@Cash.Proof.normAtom ℝ q4 ((u A)⁻¹)) q46
                                        let q48 := Cash.Proof.pre (u A) 1 q10
                                        have q49 := @Cash.Proof.cLeaf ℝ q4 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (Cash.Proof.normNeg _ _ _ q47 q49) (@Cash.Proof.aj ℝ _ _ _)
                                        have q52 := fun (q44 : u A * (u A)⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q50 q44
                                        have q53 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 (u A)))
                                        have q55 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q37
                                        have q57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (u A)) q55 (@Cash.Proof.azr ℝ q4 q56)
                                        have q58 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q57 hp
                                        have q59 := @Cash.Proof.cLeaf ℝ q4 q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q61 := fun (q54 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q37)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q54 q58 q59)
                                        have q62 := Or.resolve_left (Or.imp q43 q52 (And.right (And.right q53))) q61
                                        have q63 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q64 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Band.mu A)) q63
                                        have q65 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (v A) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q66 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (v A)) q65
                                        let q67 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (v A) 1 Cash.Proof.eps)
                                        have q68 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (u A)) q66 (@Cash.Proof.aj ℝ q4 q56 q67)
                                        have q69 := @Cash.Proof.aj ℝ q4 q67 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                        have q70 := @Cash.Proof.aj ℝ q4 q56 (Cash.Proof.node q67 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5))
                                        have q71 := Cash.Proof.normSub _ _ _ _ _ q68 q64 (Cash.Proof.left1 _ _ _ _ _ q69 q70)
                                        have q72 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q71 (mu_eq A)
                                        have q73 := Cash.Proof.heqMul _ _ _ q72 (@Cash.Proof.mulL ℝ _ q56 _ _ _ _ _ q46 (@Cash.Proof.mulL ℝ _ q67 _ _ q20 q28 _ (@Cash.Proof.mLeaf ℝ _ _ q10 q15 _ _ _ q11 rfl)
                                          (@Cash.Proof.mLeaf ℝ _ q5 q10 q26 _ _ _ q6 rfl) (@Cash.Proof.ajs ℝ q4 q20 q28)) (@Cash.Proof.aj ℝ _ _ _))
                                        have q74 := Cash.Proof.hadd _ _ _ _ _ q62 q73 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q48 _ _ rfl) (@Cash.Proof.azr ℝ _ _)) q29)
                                        have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                        have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q26) (@Eq.refl Bool true)
                                        have q77 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q15) (@Eq.refl Bool true)
                                        have q78 := @Cash.Proof.mulL ℝ _ q28 q20 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q34 q21 q35 q76 q77 (@Cash.Proof.aj ℝ q4 q34 q21)
                                        have q79 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q35
                                        have q80 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q28 q20) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q35
                                          (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q35) q75 q78 q79
                                        have q81 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                        have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q26) rfl
                                        have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q15) rfl
                                        have q84 := @Cash.Proof.mulL ℝ _ q34 q21 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q28 q20 (Cash.Proof.node q28 q20) q82 q83 (@Cash.Proof.aj ℝ q4 q28 q20)
                                        have q85 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q74 q80) (Cash.Proof.mulL _ _ _ _ _ _ q81 q84 q29)
                                        have q87 := fun (q33 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q35)) => have q86 := (Cash.Proof.hadd _ _ _ _ _ q33 q85
                                          (@Cash.Proof.both ℝ _ _ q35 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.both ℝ _ q34 q21 q28 q20 _ _ _ q27 q16 (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
                                          (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q86 :)
                                        have q89 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q48) (@Eq.refl Bool true)
                                        have q90 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q48)
                                        have q91 := Cash.Proof.heqMul _ _ _ q62 (Cash.Proof.mulL _ _ _ _ _ _ q75 q89 q90)
                                        have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q48) rfl
                                        have q93 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q48) q35
                                        have q94 := Cash.Proof.heqMul _ _ _ q73 (Cash.Proof.mulL _ _ _ _ _ _ q92 q78 q93)
                                        have q95 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q49 (@Cash.Proof.azr ℝ _ _)) q79
                                        have q97 := fun (q1 : ¬q2 = Band.mu A / u A) => have q88 := (Or.resolve_left (Or.imp q24 q32 (Cash.Proof.neCases _ _ _ q1)) q87 :); have q96 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q88
                                          (Cash.Proof.hadd _ _ _ _ _ q91 q94 q95) (@Cash.Proof.both ℝ _ _ _ _ q35 _ _ _ q18 (@Cash.Proof.both ℝ _ q28 q20 q34 q21 _ _ _ (@Cash.Proof.cLeaf ℝ _ q26 _ _ (@Eq.refl Bool true)) q19
                                          (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q96 :)
                                        exact Classical.byContradiction q97),
    log_div (vp A).ne' hp.ne',log_div A.mu_pos.ne' hp.ne']
  change _ = -2 * ((u A * log (u A) - v A * log (v A) - A.mu * log A.mu)/2)
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hp.ne',
    ← mul_assoc (u A), mul_div_cancel₀ _ hp.ne',mu_eq]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := log (u A)
   let q3 := log (u A - v A)
   let q4 := v A * (log (v A) - q2) + (u A - v A) * (q3 - q2)
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q6 := -2 * ((u A * q2 - v A * log (v A) - (u A - v A) * q3) / 2)
   let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q9 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q8 2) q9
   have q11 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (u A) 1 Cash.Proof.eps)
   have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q2 _ _ _ 1 q11) rfl
   have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (u A)) (@Cash.Proof.normAtom ℝ q8 q2) q12
   let q14 := Cash.Proof.pre (log (v A)) 1 Cash.Proof.eps
   have q15 := Cash.Proof.preL (v A) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q14)
   have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
   have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (v A)) (@Cash.Proof.normAtom ℝ q8 (log (v A))) q16
   let q18 := Cash.Proof.pre (v A) 1 q14
   have q19 := @Cash.Proof.cLeaf ℝ q8 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q20 := Cash.Proof.normSub _ _ _ _ _ q13 (Cash.Proof.normNeg _ _ _ q17 q19) (@Cash.Proof.ajs ℝ _ _ _)
   let q21 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q22 := Cash.Proof.preL (v A) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q21)
   have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q22 rfl
   have q24 := Cash.Proof.preL (u A) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q21)
   have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
   let q26 := Cash.Proof.pre (v A) 1 q21
   let q27 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
   let q28 := Cash.Proof.pre (u A) 1 q21
   let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
   have q30 := Cash.Proof.mulL _ _ _ _ _ _ q23 q25 (@Cash.Proof.ajs ℝ q8 q27 q29)
   have q31 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (u A)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (v A)) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _))
     (@Cash.Proof.normAtom ℝ q8 q3) q30
   have q32 := @Cash.Proof.cLeaf ℝ q8 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q33 := @Cash.Proof.cLeaf ℝ q8 q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q34 := @Cash.Proof.both ℝ _ q29 q27 (Cash.Proof.leaf ⟨0, 1, 0⟩ q28) (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) Cash.Proof.z Cash.Proof.z Cash.Proof.z q32 q33 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q35 := Cash.Proof.normSub _ _ _ _ _ q20 (Cash.Proof.normNeg _ _ _ q31 q34) (@Cash.Proof.ajs ℝ _ _ _)
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q37 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q8 2) q36
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q28) (@Eq.refl Bool true)
   have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q8 q26) (@Eq.refl Bool true)
   let q40 := Cash.Proof.leaf ⟨0, 1, 1⟩ q28
   let q41 := Cash.Proof.leaf ⟨1, 0, 1⟩ q26
   have q42 := Cash.Proof.mulL _ _ _ _ _ _ q38 q39 (@Cash.Proof.aj ℝ q8 q40 q41)
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q18) (@Eq.refl Bool true)
   let q44 := Cash.Proof.pre q2 1 (Cash.Proof.pre (u A) 1 Cash.Proof.eps)
   have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q8 q44) (@Eq.refl Bool true)
   let q46 := Cash.Proof.leaf ⟨0, 1, 1⟩ q18
   let q47 := Cash.Proof.leaf ⟨1, 0, 1⟩ q44
   have q48 := Cash.Proof.mulL _ _ _ _ _ _ q43 q45 (@Cash.Proof.aj ℝ q8 q46 q47)
   have q49 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q40 q41) (Cash.Proof.node q46 q47)
   have q50 := Cash.Proof.normMul _ _ _ _ _ q35 q37 (Cash.Proof.mulL _ _ _ _ _ _ q42 q48 q49)
   have q51 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q28) (@Eq.refl Bool true)
   have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q8 q26) (@Eq.refl Bool true)
   let q53 := Cash.Proof.node q29 q27
   have q54 := @Cash.Proof.mulR ℝ _ q40 q41 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q29 q27 q53 q51 q52 (@Cash.Proof.aj ℝ q8 q29 q27)
   have q55 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q18) (@Eq.refl Bool true)
   have q56 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q8 q44) (@Eq.refl Bool true)
   let q57 := Cash.Proof.leaf ⟨1, 0, 0⟩ q18
   let q58 := Cash.Proof.leaf ⟨0, 1, 0⟩ q44
   have q59 := Cash.Proof.mulR _ _ _ _ _ _ q55 q56 (@Cash.Proof.aj ℝ q8 q57 q58)
   have q60 := @Cash.Proof.aj ℝ q8 q53 (Cash.Proof.node q57 q58)
   have q61 := Cash.Proof.normMul _ _ _ _ _ q10 (Eq.trans (@Cash.Rules.div_rule ℝ _ _ _) q50) (Cash.Proof.mulR _ _ _ _ _ _ q54 q59 q60)
   let q62 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q63 := Cash.Proof.preL (v A) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q62)
   have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q63 rfl
   let q65 := Cash.Proof.pre (v A) 1 q62
   have q66 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q65) q57
   have q67 := @Cash.Proof.cLeaf ℝ q8 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q68 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) q67
   have q69 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q14) (Cash.Proof.leaf ⟨0, 1, 0⟩ q62)
   have q70 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (log (v A))) q68 q69
   have q71 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (v A)) q70 (Cash.Proof.mulR _ _ _ _ _ _ q64 q16 q66)
   have q72 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (v A) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q73 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (v A)) q72
   have q74 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (u A) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (v A) 1 Cash.Proof.eps))
   have q75 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (u A)) q73 q74
   have q76 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q3) q68 (@Cash.Proof.ajs ℝ _ _ _)
   have q77 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q63 rfl
   have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q2 _ _ _ 1 q11) rfl
   let q79 := Cash.Proof.leaf ⟨1, 0, 0⟩ q65
   have q80 := Cash.Proof.mulL _ _ _ _ _ _ q77 q78 (@Cash.Proof.ajs ℝ q8 q79 q58)
   have q81 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.node q58 q79) q53
   have q82 := Cash.Proof.normMul _ _ _ _ _ q75 q76 (Cash.Proof.mulR _ _ _ _ _ _ q80 q30 q81)
   have q83 := @Cash.Proof.cLeaf ℝ q8 q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q84 := @Cash.Proof.right1 ℝ _ q58 q79 (Cash.Proof.leaf ⟨0, 1, 0⟩ q65) Cash.Proof.z q58 q83 (@Cash.Proof.azr ℝ q8 q58)
   have q85 := Cash.Proof.left1 _ _ _ _ _ q84 (@Cash.Proof.aj ℝ q8 q57 q58)
   have q86 := Cash.Proof.normAdd _ _ _ _ _ q71 q82 (Cash.Proof.right1 _ _ _ _ _ q85 q60)
   have q87 := @Cash.Proof.cLeaf ℝ q8 q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q88 := @Cash.Proof.both ℝ _ q57 q58 (Cash.Proof.leaf ⟨0, 1, 0⟩ q18) (Cash.Proof.leaf ⟨1, 0, 0⟩ q44) Cash.Proof.z Cash.Proof.z Cash.Proof.z q19 q87 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q89 := Cash.Proof.both _ _ _ _ _ _ _ q34 q88 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q90 := Cash.Proof.normSub _ _ _ _ _ q61 (Cash.Proof.normNeg _ _ _ q86 q89) q89
   have q91 := fun (q7 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q6) => Cash.Proof.certify _ _ _ _ q90 q7
   have q94 := fun (q92 : Cash.Proof.cmp Cash.Proof.Kind.gt q6 q4) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q4 q6 _ _ _ q86 (@Cash.Proof.normNeg ℝ _ q6 _ _ q61 q89) q89) q92
   have q96 := @Cash.Proof.mzl ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q97 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q8) q96
   have q99 := fun (q95 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q98 := (Cash.Proof.hadd _ _ _ _ _ q95 q97 (@Cash.Proof.azl ℝ q8 Cash.Proof.z) :); (Cash.Proof.hfalse q98 :)
   have q102 := fun (q1 : ¬q4 = q6) => have q100 := (Or.resolve_left (Or.imp q91 q94 (Cash.Proof.neCases _ _ _ q1)) q99 :); have q101 := (Cash.Proof.hadd _ _ _ _ _ q100 (@Cash.Proof.hz ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z) :);
     (Cash.Proof.hfalse q101 :)
   exact Classical.byContradiction q102)

lemma diagonal [IsGalois ℚ K] [IsTotallyComplex K] (A : Band) (hr : A.b ≤ 2*A.a) :
    kernel K A A 0 0 = 2 * d K * A.target K := by
  have half : 1/2 ≤ v A / u A := by
    rw [v,u,inv_div_inv]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q4 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre A.a 1 Cash.Proof.eps)
     have q5 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q4 rfl
     have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 A.a) q5
     let q7 := Cash.Proof.pre A.b 1 Cash.Proof.eps
     have q8 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 A.b) q8
     let q10 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
     have q11 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre A.a 1 Cash.Proof.eps)) q10
     have q12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q6 q9 q11) hr
     have q15 := fun (q13 : 0 < A.b⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
       (@Cash.Proof.azr ℝ _ _)) q13
     have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q9 (@Cash.Proof.azl ℝ q3 q10)
     have q19 := fun (q16 : A.b ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 q16
     have q20 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 A.b))
     have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q23 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
     have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 A.b) q22 q23
     have q25 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q24 (Band.pos' A)
     have q26 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q28 := fun (q21 : Cash.Proof.Holds Cash.Proof.Kind.ge q10) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q21 q25 q26)
     have q29 := Or.resolve_right (Or.imp q15 q19 (And.left q20)) q28
     let q30 := Cash.Proof.pre A.b⁻¹ 1 Cash.Proof.eps
     have q31 := Cash.Proof.preL A.b _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q30)
     have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q31 rfl
     have q33 := Cash.Proof.preL A.a _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q30)
     have q34 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q33 rfl
     let q35 := Cash.Proof.pre A.b 1 q30
     let q36 := Cash.Proof.leaf ⟨0, 1, 0⟩ q35
     let q37 := Cash.Proof.pre A.a 1 q30
     have q38 := @Cash.Proof.aj ℝ q3 q36 (Cash.Proof.leaf ⟨2, 0, 0⟩ q37)
     have q39 := Cash.Proof.hmul _ _ _ _ _ q12 q29 (Cash.Proof.mulL _ _ _ _ _ _ q32 q34 q38)
     have q42 := fun (q40 : A.b = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q17 q40
     have q44 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q36
     have q45 := @Cash.Proof.cLeaf ℝ q3 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
     have q47 := @Cash.Proof.normMul ℝ _ A.b (A.b⁻¹) (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.leaf ⟨1, 0, 0⟩ q30) (Cash.Proof.leaf ⟨1, 0, 0⟩ q35) (@Cash.Proof.normAtom ℝ q3 A.b) (@Cash.Proof.normAtom ℝ q3 (A.b⁻¹)) q46
     have q48 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (Cash.Proof.normNeg _ _ _ q47 q45) q44
     have q50 := fun (q43 : A.b * A.b⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q48 q43
     have q53 := fun (q51 : Cash.Proof.Holds Cash.Proof.Kind.eq q10) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q51 q25 q26)
     have q54 := Or.resolve_left (Or.imp q42 q50 (And.right (And.right q20))) q53
     have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
     have q56 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q35) (@Eq.refl Bool true)
     have q57 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q35)
     have q58 := Cash.Proof.heqMul _ _ _ q54 (Cash.Proof.mulL _ _ _ _ _ _ q55 q56 q57)
     have q59 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
     have q60 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q59
     have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
     have q62 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q60 q61
     have q63 := @Cash.Proof.cLeaf ℝ q3 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
     have q65 := @Cash.Proof.normMul ℝ _ A.a (A.b⁻¹) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre A.a 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q30) (Cash.Proof.leaf ⟨1, 0, 0⟩ q37) (@Cash.Proof.normAtom ℝ q3 A.a)
       (@Cash.Proof.normAtom ℝ q3 (A.b⁻¹)) q64
     have q66 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 A.a A.b) q65) q63
     have q67 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 1 2) q62) q66 (@Cash.Proof.aj ℝ _ _ _)
     have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
     have q70 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q3 q37) (@Eq.refl Bool true)
     have q71 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ q37)
     have q75 := fun (q1 : ¬1 / 2 ≤ A.a / A.b) => have q68 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q67 (Cash.Proof.negLE _ _ _ q1) :); have q72 := (Cash.Proof.hmul _ _ _ _ _ q68 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl)
       (Cash.Proof.mulL _ _ _ _ _ _ q69 q70 q71) :); have q73 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q58 q72 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
       (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q74 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q39 q73 (@Cash.Proof.both ℝ _ q36 _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q35 _ _ (@Eq.refl Bool true))
       (@Cash.Proof.cLeaf ℝ _ q37 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q74 :)
     exact Classical.byContradiction q75)
  rw [kernel,zero_div,exp_zero,one_mul,one_mul,shift_zero,
    corners,glass_self K (up A),glass_self K (vp A),glass_symm K (v A) (u A),
    glass_explicit K (vp A) (vu A).le,ramps_zero K half,
    offsetTerm,C,k_complex,Nat.cast_one,div_one,mul_assoc (_ / 2) (u A), arch_edge,
    ← mu_eq,Band.target,ell_logs,show wt K = (d K)⁻¹ from rfl]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _ _
   let q2 := log (v A)
   let q3 := log (u A)
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q5 := Band.mu A * (q2 - q3 + (d K / 2 * eulerMascheroniConstant - d K / 2 * (rdLog K - log (2 * π)))) + d K / 2 * (-2 * Band.edge A) + u A * 0
   let q6 := 0 - q5 - q5 + 0
   let q7 := 2 * d K * (Band.mu A * ((rdLog K - log (2 * π) - eulerMascheroniConstant) / 2 + (d K)⁻¹ * (q3 - q2)) + Band.edge A)
   let q9 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q10 := Cash.Proof.pre (d K) 1 Cash.Proof.eps
   have q11 := @Cash.Proof.cLeaf ℝ q9 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 (d K)) q11
   have q13 := @Cash.Proof.azl ℝ q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
   have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q9) q12 q13
   have q16 := fun (q8 : d K = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q14 q8
   have q18 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (d K)) (@Cash.Proof.normAtom ℝ q9 (d K)) (@Cash.Proof.normAtom ℝ q9 ((d K)⁻¹))
   let q19 := Cash.Proof.pre (d K)⁻¹ 1 Cash.Proof.eps
   have q20 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q19)
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
   have q22 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (d K)) q18 q21
   let q23 := Cash.Proof.pre (d K) 1 q19
   have q24 := @Cash.Proof.cLeaf ℝ q9 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q9) (Cash.Proof.normNeg _ _ _ q22 q24) (@Cash.Proof.aj ℝ _ _ _)
   have q27 := fun (q17 : d K * (d K)⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q25 q17
   have q28 := And.right (And.right (@Cash.Rules.inv_rule ℝ q9 (d K)))
   have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q9) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q31 := @Cash.Proof.azr ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
   have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (d K)) q30 q31
   have q33 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q32 (@d_pos _ _ qi2)
   have q34 := @Cash.Proof.cLeaf ℝ q9 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q36 := fun (q29 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q29 q33 q34)
   have q37 := Or.resolve_left (Or.imp q16 q27 (And.right (And.right q28))) q36
   have q38 := @Cash.Proof.preR ℝ _ q2 q23 Cash.Proof.eps q23 1 (@Cash.Proof.epsR ℝ q9 q23)
   let q39 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q40 := @Cash.Proof.preR ℝ _ (Band.mu A) q23 q39 (Cash.Proof.pre q2 1 q23) 1 q38
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q40 (@Eq.refl Bool true)
   have q42 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q23)
   let q43 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q44 := @Cash.Proof.preR ℝ _ (Band.mu A) q23 q43 (Cash.Proof.pre q3 1 q23) 1 q42
   have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q44 (@Eq.refl Bool true)
   let q46 := Cash.Proof.pre (Band.mu A) 1 (Cash.Proof.pre q2 1 q23)
   let q47 := Cash.Proof.leaf ⟨0, 1, 0⟩ q46
   let q48 := Cash.Proof.pre (Band.mu A) 1 (Cash.Proof.pre q3 1 q23)
   let q49 := Cash.Proof.leaf ⟨1, 0, 0⟩ q48
   have q50 := Cash.Proof.mulR _ _ _ _ _ _ q41 q45 (@Cash.Proof.ajs ℝ q9 q47 q49)
   let q51 := Cash.Proof.pre (Band.mu A) 1 q39
   have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q51) (@Eq.refl Bool true)
   let q53 := Cash.Proof.pre (Band.mu A) 1 q43
   have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q9 q53) (@Eq.refl Bool true)
   let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ q51
   let q56 := Cash.Proof.leaf ⟨0, 1, 0⟩ q53
   have q57 := Cash.Proof.mulR _ _ _ _ _ _ q52 q54 (@Cash.Proof.aj ℝ q9 q55 q56)
   have q58 := @Cash.Proof.ajs ℝ q9 (Cash.Proof.node q55 q56) (Cash.Proof.node q49 q47)
   have q59 := Cash.Proof.heqMul _ _ _ q37 (Cash.Proof.mulL _ _ _ _ _ _ q57 q50 q58)
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q10) rfl
   have q62 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q9 2) (@Cash.Proof.normAtom ℝ q9 (d K)) q61
   have q63 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q64 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 (log (2 * π))) q63
   let q65 := Cash.Proof.pre (rdLog K) 1 Cash.Proof.eps
   have q66 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q65) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps))
   have q67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (rdLog K)) q64 q66
   have q68 := @Cash.Proof.normAtom ℝ q9 eulerMascheroniConstant
   have q69 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q70 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps))
   have q71 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q65) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
     (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps)))
   have q72 := Cash.Proof.normSub _ _ _ _ _ q67 (Cash.Proof.normNeg _ _ _ q68 q69) (Cash.Proof.left1 _ _ _ _ _ q70 q71)
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
   have q74 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q9 2) q73
   have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q65) rfl
   have q76 := @Cash.Proof.epsR ℝ q9 (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps)
   have q77 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q76 rfl
   have q78 := @Cash.Proof.epsR ℝ q9 (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps)
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q78 (@Eq.refl Bool true)
   have q80 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps))
   have q81 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 1⟩ q65) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩
     (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps)))
   have q82 := Cash.Proof.mulL _ _ _ _ _ _ q75 (Cash.Proof.mulL _ _ _ _ _ _ q79 q77 q80) q81
   have q83 := Eq.trans (@Cash.Rules.div_rule ℝ _ _ _) (Cash.Proof.normMul _ _ _ _ _ q72 q74 q82)
   have q84 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q19)
   have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q84 rfl
   have q86 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q19)
   have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q86 rfl
   let q88 := Cash.Proof.pre q3 1 q19
   let q89 := Cash.Proof.pre q2 1 q19
   have q90 := @Cash.Proof.ajs ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q88) (Cash.Proof.leaf ⟨0, 1, 0⟩ q89)
   have q91 := @Cash.Proof.cLeaf ℝ q9 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q92 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q2) q91
   have q93 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q43) (Cash.Proof.leaf ⟨0, 1, 0⟩ q39)
   have q94 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q3) q92 q93
   have q95 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 ((d K)⁻¹)) q94 (Cash.Proof.mulR _ _ _ _ _ _ q85 q87 q90)
   have q96 := Cash.Proof.normAdd _ _ _ _ _ q83 q95 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q97 := Cash.Proof.preL (Band.mu A) _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q65)
   have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q97 rfl
   have q99 := @Cash.Proof.preL ℝ _ (Band.mu A) Cash.Proof.eps q88 q88 1 (@Cash.Proof.epsL ℝ q9 q88)
   have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q99 (@Eq.refl Bool true)
   let q101 := Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (Band.mu A) 1 q65)
   let q102 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Band.mu A) 1 q88)
   have q103 := Cash.Proof.mulR _ _ _ _ _ _ q98 q100 (@Cash.Proof.aj ℝ q9 q101 q102)
   have q104 := @Cash.Proof.preL ℝ _ (Band.mu A) Cash.Proof.eps q89 q89 1 (@Cash.Proof.epsL ℝ q9 q89)
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q104 (@Eq.refl Bool true)
   let q106 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Band.mu A) 1 q89)
   have q107 := @Cash.Proof.ajs ℝ q9 q106 (Cash.Proof.node q101 q102)
   have q108 := @Cash.Proof.epsL ℝ q9 (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps)
   have q109 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (Cash.Proof.preL (Band.mu A) _ _ _ 1 q108) (@Eq.refl Bool true)
   have q110 := @Cash.Proof.epsL ℝ q9 (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps)
   have q111 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (Cash.Proof.preL (Band.mu A) _ _ _ 1 q110) rfl
   let q112 := Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Band.mu A) 1 (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps))
   let q113 := Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Band.mu A) 1 (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps))
   have q114 := Cash.Proof.mulR _ _ _ _ _ _ q109 q111 (@Cash.Proof.aj ℝ q9 q112 q113)
   have q115 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q105 q103 q107) q114 (@Cash.Proof.ajs ℝ _ _ _)
   have q116 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (Band.mu A)) q96 q115
   let q117 := Cash.Proof.pre (Band.edge A) 1 Cash.Proof.eps
   have q118 := @Cash.Proof.aj ℝ q9 q102 (Cash.Proof.leaf ⟨1, 0, 0⟩ q117)
   let q119 := Cash.Proof.node q102 (Cash.Proof.leaf ⟨1, 0, 0⟩ q117)
   have q120 := Cash.Proof.left1 _ _ _ _ _ q118 (@Cash.Proof.aj ℝ q9 q101 q119)
   let q121 := Cash.Proof.node q101 q119
   have q122 := Cash.Proof.left0 _ _ _ _ _ q120 (@Cash.Proof.aj ℝ q9 q121 q106)
   have q123 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q112 q113) (Cash.Proof.node q121 q106)
   have q124 := Cash.Proof.normAdd _ _ _ _ _ q116 (@Cash.Proof.normAtom ℝ q9 (Band.edge A)) (Cash.Proof.left1 _ _ _ _ _ q122 q123)
   have q125 := Cash.Proof.preR (Band.mu A) _ _ _ 1 (Cash.Proof.preL (d K) _ _ _ 1 q108)
   have q126 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) q125 (@Eq.refl Bool true)
   have q127 := Cash.Proof.preR (Band.mu A) _ _ _ 1 (Cash.Proof.preL (d K) _ _ _ 1 q110)
   have q128 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) q127 (@Eq.refl Bool true)
   let q129 := Cash.Proof.pre (d K) 1 (Cash.Proof.pre (log (2 * π)) 1 Cash.Proof.eps)
   let q130 := Cash.Proof.pre (Band.mu A) 1 q129
   let q131 := Cash.Proof.leaf ⟨0, 1, 0⟩ q130
   let q132 := Cash.Proof.pre (d K) 1 (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps)
   let q133 := Cash.Proof.pre (Band.mu A) 1 q132
   let q134 := Cash.Proof.leaf ⟨0, 1, 0⟩ q133
   have q135 := Cash.Proof.mulR _ _ _ _ _ _ q126 q128 (@Cash.Proof.aj ℝ q9 q131 q134)
   have q136 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q117)
   have q137 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q136 rfl
   have q138 := @Cash.Proof.preR ℝ _ (Band.mu A) q10 q88 (Cash.Proof.pre q3 1 q23) 1 (Cash.Proof.preR q3 _ _ _ 1 q20)
   have q139 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q138 (@Eq.refl Bool true)
   let q140 := Cash.Proof.leaf ⟨2, 0, 0⟩ q48
   let q141 := Cash.Proof.pre (d K) 1 q117
   let q142 := Cash.Proof.leaf ⟨2, 0, 0⟩ q141
   have q143 := Cash.Proof.mulR _ _ _ _ _ _ q139 q137 (@Cash.Proof.aj ℝ q9 q140 q142)
   have q144 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q65)
   have q145 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (Band.mu A) _ _ _ 1 q144) (@Eq.refl Bool true)
   let q146 := Cash.Proof.pre (d K) 1 q65
   let q147 := Cash.Proof.pre (Band.mu A) 1 q146
   let q148 := Cash.Proof.leaf ⟨1, 0, 0⟩ q147
   let q149 := Cash.Proof.node q140 q142
   have q150 := Cash.Proof.mulR _ _ _ _ _ _ q145 q143 (@Cash.Proof.aj ℝ q9 q148 q149)
   have q151 := @Cash.Proof.preR ℝ _ (Band.mu A) q10 q89 (Cash.Proof.pre q2 1 q23) 1 (Cash.Proof.preR q2 _ _ _ 1 q20)
   have q152 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q151 (@Eq.refl Bool true)
   let q153 := Cash.Proof.leaf ⟨0, 2, 0⟩ q46
   have q154 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q148 q149) q153
   have q155 := Cash.Proof.mulR _ _ _ _ _ _ q135 (Cash.Proof.mulR _ _ _ _ _ _ q150 q152 q154) (@Cash.Proof.ajs ℝ _ _ _)
   have q156 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q9 2) q73
   have q157 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q10) rfl
   have q158 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (d K)) q156 q157
   have q159 := Eq.trans (@Cash.Rules.div_rule ℝ q9 (d K) 2) q158
   have q160 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (Cash.Proof.preL (d K) _ _ _ 1 q110) rfl
   let q161 := Cash.Proof.leaf ⟨1, 0, 1⟩ q132
   have q162 := @Cash.Proof.normMul ℝ _ (d K / 2) eulerMascheroniConstant (Cash.Proof.leaf ⟨1, 0, 1⟩ q10) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps)) q161 q159 q68 q160
   have q163 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q9 2) q73
   have q164 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (d K)) q163 q157
   have q165 := Eq.trans (@Cash.Rules.div_rule ℝ q9 (d K) 2) q164
   have q166 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q144 rfl
   have q167 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (Cash.Proof.preL (d K) _ _ _ 1 q108) rfl
   have q168 := @Cash.Proof.ajs ℝ q9 (Cash.Proof.leaf ⟨1, 0, 1⟩ q146) (Cash.Proof.leaf ⟨0, 1, 1⟩ q129)
   have q169 := Cash.Proof.normMul _ _ _ _ _ q165 q67 (Cash.Proof.mulR _ _ _ _ _ _ q166 q167 q168)
   have q170 := @Cash.Proof.cLeaf ℝ q9 q129 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q171 := @Cash.Proof.cLeaf ℝ q9 q146 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   let q172 := Cash.Proof.leaf ⟨1, 0, 1⟩ q129
   have q173 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 1⟩ q129) (Cash.Proof.leaf ⟨1, 0, 1⟩ q146) q172 (Cash.Proof.leaf ⟨0, 1, 1⟩ q146) Cash.Proof.z Cash.Proof.z Cash.Proof.z q170 q171 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q174 := Cash.Proof.normSub _ _ _ _ _ q162 (Cash.Proof.normNeg _ _ _ q169 q173) (@Cash.Proof.right0 ℝ _ q172 _ q161 _ _ (@Cash.Proof.ajs ℝ _ q161 q172) (@Cash.Proof.aj ℝ _ _ _))
   let q175 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
   let q176 := Cash.Proof.node q175 q161
   have q177 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q175 q161) (@Cash.Proof.aj ℝ q9 q172 q176)
   let q178 := Cash.Proof.leaf ⟨0, 1, 0⟩ q43
   let q179 := Cash.Proof.node q172 q176
   have q180 := Cash.Proof.left1 _ _ _ _ _ q177 (@Cash.Proof.aj ℝ q9 q178 q179)
   have q181 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q178 q179) (Cash.Proof.leaf ⟨0, 1, 1⟩ q146)
   have q182 := @Cash.Proof.cLeaf ℝ q9 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q183 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q3) q182
   have q184 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q2) q183 (@Cash.Proof.ajs ℝ q9 q175 q178)
   have q185 := Cash.Proof.normAdd _ _ _ _ _ q184 q174 (Cash.Proof.right0 _ _ _ _ _ q180 q181)
   have q186 := Cash.Proof.preL (Band.mu A) _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q43)
   have q187 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q186 rfl
   have q188 := @Cash.Proof.preL ℝ _ (Band.mu A) Cash.Proof.eps q129 q129 1 (@Cash.Proof.epsL ℝ q9 q129)
   have q189 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q188 (@Eq.refl Bool true)
   have q190 := Cash.Proof.preL (Band.mu A) _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q39)
   have q191 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q190 rfl
   have q192 := @Cash.Proof.preL ℝ _ (Band.mu A) Cash.Proof.eps q132 q132 1 (@Cash.Proof.epsL ℝ q9 q132)
   have q193 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q192 (@Eq.refl Bool true)
   let q194 := Cash.Proof.leaf ⟨1, 0, 1⟩ q133
   have q195 := Cash.Proof.mulR _ _ _ _ _ _ q191 q193 (@Cash.Proof.ajs ℝ q9 q55 q194)
   let q196 := Cash.Proof.leaf ⟨1, 0, 1⟩ q130
   let q197 := Cash.Proof.node q194 q55
   have q198 := Cash.Proof.mulR _ _ _ _ _ _ q189 q195 (@Cash.Proof.aj ℝ q9 q196 q197)
   let q199 := Cash.Proof.node q196 q197
   have q200 := Cash.Proof.mulR _ _ _ _ _ _ q187 q198 (@Cash.Proof.ajs ℝ q9 q56 q199)
   have q201 := @Cash.Proof.preL ℝ _ (Band.mu A) Cash.Proof.eps q146 q146 1 (@Cash.Proof.epsL ℝ q9 q146)
   have q202 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q201 (@Eq.refl Bool true)
   have q203 := @Cash.Proof.ajs ℝ q9 (Cash.Proof.node q199 q56) (Cash.Proof.leaf ⟨0, 1, 1⟩ q147)
   have q204 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (Band.mu A)) q185 (Cash.Proof.mulR _ _ _ _ _ _ q200 q202 q203)
   have q205 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q9 2) q73
   have q206 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (d K)) q205 q157
   have q207 := Eq.trans (@Cash.Rules.div_rule ℝ q9 (d K) 2) q206
   have q208 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q209 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q9 2) q208
   have q210 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q9 q117) rfl
   have q211 := Cash.Proof.normMul _ _ _ _ _ q209 (@Cash.Proof.normAtom ℝ q9 (Band.edge A)) q210
   have q212 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) q136 rfl
   have q213 := Cash.Proof.normAdd _ _ _ _ _ q204 (Cash.Proof.normMul _ _ _ _ _ q207 q211 q212) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q214 := @Cash.Proof.mzr ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (u A) 1 Cash.Proof.eps))
   have q215 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (u A)) (@Cash.Proof.normZero ℝ q9) q214
   have q216 := Cash.Proof.normAdd _ _ _ _ _ q213 q215 (@Cash.Proof.azr ℝ _ _)
   have q217 := @Cash.Proof.cLeaf ℝ q9 q53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q218 := @Cash.Proof.cLeaf ℝ q9 q130 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q219 := @Cash.Proof.cLeaf ℝ q9 q133 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q220 := @Cash.Proof.cLeaf ℝ q9 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q221 := Cash.Proof.leaf ⟨0, 1, 0⟩ q51
   have q222 := @Cash.Proof.both ℝ _ q194 q55 (Cash.Proof.leaf ⟨0, 1, 1⟩ q133) q221 Cash.Proof.z Cash.Proof.z Cash.Proof.z q219 q220 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q223 := Cash.Proof.both _ _ _ _ _ _ _ q218 q222 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q224 := Cash.Proof.both _ _ _ _ _ _ _ q223 q217 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q225 := @Cash.Proof.cLeaf ℝ q9 q147 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q226 := @Cash.Proof.cLeaf ℝ q9 q141 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q227 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 1⟩ q147) (Cash.Proof.leaf ⟨0, 1, 0⟩ q141) (Cash.Proof.leaf ⟨1, 0, 1⟩ q147) (Cash.Proof.leaf ⟨1, 0, 0⟩ q141) Cash.Proof.z Cash.Proof.z Cash.Proof.z q225 q226
     (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q228 := Cash.Proof.both _ _ _ _ _ _ _ q227 q224 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q229 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q9) (Cash.Proof.normNeg _ _ _ q216 q228) (@Cash.Proof.azl ℝ _ _)
   have q230 := @Cash.Proof.aLeaf ℝ q9 q53 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q231 := @Cash.Proof.aLeaf ℝ q9 q130 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
   have q232 := @Cash.Proof.aLeaf ℝ q9 q133 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
   have q233 := @Cash.Proof.aLeaf ℝ q9 q51 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let q234 := Cash.Proof.leaf ⟨0, 2, 0⟩ q51
   have q235 := Cash.Proof.both _ _ _ _ _ _ _ q232 q233 (@Cash.Proof.aj ℝ q9 q134 q234)
   let q236 := Cash.Proof.node q134 q234
   have q237 := Cash.Proof.both _ _ _ _ _ _ _ q231 q235 (@Cash.Proof.aj ℝ q9 q131 q236)
   let q238 := Cash.Proof.node q131 q236
   let q239 := Cash.Proof.leaf ⟨2, 0, 0⟩ q53
   have q240 := Cash.Proof.both _ _ _ _ _ _ _ q237 q230 (@Cash.Proof.aj ℝ q9 q238 q239)
   have q241 := @Cash.Proof.aLeaf ℝ q9 q147 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
   have q242 := @Cash.Proof.aLeaf ℝ q9 q141 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q243 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 1⟩ q147) (Cash.Proof.leaf ⟨1, 0, 0⟩ q141) (Cash.Proof.leaf ⟨1, 0, 1⟩ q147) (Cash.Proof.leaf ⟨1, 0, 0⟩ q141) q148 q142 (Cash.Proof.node q148 q142) q241 q242
     (@Cash.Proof.aj ℝ q9 q148 q142)
   have q244 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q148 q142) (Cash.Proof.node q238 q239)
   have q245 := Cash.Proof.normSub _ _ _ _ _ q229 (Cash.Proof.normNeg _ _ _ q216 q228) (Cash.Proof.both _ _ _ _ _ _ _ q243 q240 q244)
   have q246 := Cash.Proof.normAdd _ _ _ _ _ q245 (@Cash.Proof.normZero ℝ q9) (@Cash.Proof.azr ℝ _ _)
   have q247 := @Cash.Proof.cLeaf ℝ q9 q53 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q248 := @Cash.Proof.cLeaf ℝ q9 q130 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q249 := @Cash.Proof.cLeaf ℝ q9 q133 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q250 := @Cash.Proof.cLeaf ℝ q9 q51 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q251 := Cash.Proof.leaf ⟨2, 0, 0⟩ q51
   have q252 := @Cash.Proof.both ℝ _ q134 q234 (Cash.Proof.leaf ⟨1, 0, 0⟩ q133) q251 Cash.Proof.z Cash.Proof.z Cash.Proof.z q249 q250 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q253 := Cash.Proof.both _ _ _ _ _ _ _ q248 q252 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q254 := Cash.Proof.both _ _ _ _ _ _ _ q253 q247 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q255 := @Cash.Proof.cLeaf ℝ q9 q147 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q256 := @Cash.Proof.cLeaf ℝ q9 q141 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q257 := @Cash.Proof.both ℝ _ q148 q142 (Cash.Proof.leaf ⟨0, 1, 0⟩ q147) (Cash.Proof.leaf ⟨0, 2, 0⟩ q141) Cash.Proof.z Cash.Proof.z Cash.Proof.z q255 q256 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q258 := Cash.Proof.both _ _ _ _ _ _ _ q257 q254 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q259 := @Cash.Proof.left1 ℝ _ q140 q142 (Cash.Proof.leaf ⟨0, 2, 0⟩ q141) Cash.Proof.z q140 q256 (@Cash.Proof.azr ℝ q9 q140)
   have q260 := Cash.Proof.both _ _ _ _ _ _ _ q255 q259 (@Cash.Proof.azl ℝ q9 q140)
   have q261 := Cash.Proof.left0 _ _ _ _ _ q260 (@Cash.Proof.aj ℝ q9 q140 q153)
   have q262 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q133) q251 q134 Cash.Proof.z q251 q249 (@Cash.Proof.azl ℝ q9 q251)
   have q263 := Cash.Proof.both _ _ _ _ _ _ _ q248 q262 (@Cash.Proof.azl ℝ q9 q251)
   let q264 := Cash.Proof.leaf ⟨0, 2, 0⟩ q53
   have q265 := Cash.Proof.right0 _ _ _ _ _ q263 (@Cash.Proof.aj ℝ q9 q251 q264)
   have q266 := Cash.Proof.both _ _ _ _ _ _ _ q261 q265 (@Cash.Proof.aj ℝ _ _ _)
   have q267 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q62 q124 q155) (Cash.Proof.normNeg _ _ _ q246 q258) q266
   have q268 := fun (q60 : Cash.Proof.cmp Cash.Proof.Kind.gt q6 q7) => Cash.Proof.certify _ _ _ _ q267 q60
   have q270 := @Cash.Proof.cLeaf ℝ q9 q46 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q271 := @Cash.Proof.cLeaf ℝ q9 q48 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   let q272 := Cash.Proof.leaf ⟨0, 2, 0⟩ q48
   have q273 := @Cash.Proof.both ℝ _ q140 q142 q272 (Cash.Proof.leaf ⟨0, 2, 0⟩ q141) Cash.Proof.z Cash.Proof.z Cash.Proof.z q271 q256 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q274 := Cash.Proof.both _ _ _ _ _ _ _ q255 q273 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q275 := Cash.Proof.both _ _ _ _ _ _ _ q274 q270 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q276 := Cash.Proof.both _ _ _ _ _ _ _ q275 (@Cash.Proof.both ℝ _ q131 q134 _ _ _ _ _ q248 q249 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q277 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normMul _ _ _ _ _ q62 q124 q155) q276
   have q278 := @Cash.Proof.right1 ℝ _ q272 (Cash.Proof.leaf ⟨0, 2, 0⟩ q141) q142 Cash.Proof.z q272 q256 (@Cash.Proof.azr ℝ q9 q272)
   have q279 := Cash.Proof.both _ _ _ _ _ _ _ q255 q278 (@Cash.Proof.azl ℝ q9 q272)
   let q280 := Cash.Proof.leaf ⟨2, 0, 0⟩ q46
   have q281 := Cash.Proof.right0 _ _ _ _ _ q279 (@Cash.Proof.aj ℝ q9 q272 q280)
   have q282 := @Cash.Proof.left0 ℝ _ q134 q234 (Cash.Proof.leaf ⟨1, 0, 0⟩ q133) Cash.Proof.z q234 q249 (@Cash.Proof.azl ℝ q9 q234)
   have q283 := Cash.Proof.both _ _ _ _ _ _ _ q248 q282 (@Cash.Proof.azl ℝ q9 q234)
   have q284 := Cash.Proof.left0 _ _ _ _ _ q283 (@Cash.Proof.aj ℝ q9 q234 q239)
   have q285 := Cash.Proof.both _ _ _ _ _ _ _ q281 q284 (@Cash.Proof.aj ℝ _ _ _)
   have q287 := fun (q269 : Cash.Proof.cmp Cash.Proof.Kind.gt q7 q6) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q246 q277 q285) q269
   let q289 := Cash.Proof.node q140 q153
   let q290 := Cash.Proof.node q251 q264
   have q291 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q48) (@Eq.refl Bool true)
   have q292 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q9 q46) (@Eq.refl Bool true)
   have q293 := @Cash.Proof.mulL ℝ _ q49 q47 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q140 q153 q289 q291 q292 (@Cash.Proof.aj ℝ q9 q140 q153)
   have q294 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q51) (@Eq.refl Bool true)
   have q295 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q9 q53) (@Eq.refl Bool true)
   have q296 := @Cash.Proof.mulL ℝ _ q55 q56 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q251 q264 q290 q294 q295 (@Cash.Proof.aj ℝ q9 q251 q264)
   have q297 := @Cash.Proof.mulL ℝ _ (Cash.Proof.node q49 q47) (Cash.Proof.node q55 q56) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q289 q290 (Cash.Proof.node q289 q290) q293 q296 (@Cash.Proof.aj ℝ q9 q289 q290)
   have q298 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q9 q48) rfl
   have q299 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q46) rfl
   have q300 := @Cash.Proof.mulL ℝ _ q140 q153 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q272 q280 (Cash.Proof.node q272 q280) q298 q299 (@Cash.Proof.aj ℝ q9 q272 q280)
   have q301 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q9 q51) rfl
   have q302 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q53) rfl
   have q303 := @Cash.Proof.mulL ℝ _ q251 q264 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q234 q239 (Cash.Proof.node q234 q239) q301 q302 (@Cash.Proof.aj ℝ q9 q234 q239)
   have q304 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q272 q280) (Cash.Proof.node q234 q239)
   have q305 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q59 q297) (Cash.Proof.mulL _ _ _ _ _ _ q300 q303 q304)
   have q307 := fun (q288 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q289 q290)) => have q306 := (Cash.Proof.hadd _ _ _ _ _ q288 q305 (@Cash.Proof.both ℝ _ q289 q290 _ _ _ _ _
     (@Cash.Proof.both ℝ _ q140 q153 q272 q280 _ _ _ q271 q270 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) (@Cash.Proof.both ℝ _ q251 q264 q234 q239 _ _ _ (@Cash.Proof.cLeaf ℝ _ q51 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q53 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) :); (Cash.Proof.hfalse q306 :)
   have q309 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q48) rfl
   have q310 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q46) rfl
   let q311 := Cash.Proof.leaf ⟨0, 1, 0⟩ q48
   let q312 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
   have q313 := Cash.Proof.mulL _ _ _ _ _ _ q309 q310 (@Cash.Proof.aj ℝ q9 q311 q312)
   have q314 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q51) rfl
   have q315 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q53) rfl
   let q316 := Cash.Proof.leaf ⟨1, 0, 0⟩ q53
   have q317 := Cash.Proof.mulL _ _ _ _ _ _ q314 q315 (@Cash.Proof.aj ℝ q9 q221 q316)
   have q318 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q311 q312) (Cash.Proof.node q221 q316)
   have q321 := fun (q1 : ¬q6 = q7) => have q308 := (Or.resolve_left (Or.imp q268 q287 (Cash.Proof.neCases _ _ _ q1)) q307 :); have q319 := (Cash.Proof.hmul _ _ _ _ _ q308 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl)
     (Cash.Proof.mulL _ _ _ _ _ _ q313 q317 q318) :); have q320 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q59 q319 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q49 q47 q311 q312 _ _ _ (@Cash.Proof.cLeaf ℝ _ q48 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q46 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) (@Cash.Proof.both ℝ _ q55 q56 q221 q316 _ _ _ q220 q217 (@Cash.Proof.azl ℝ q9 Cash.Proof.z))
     (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) :); (Cash.Proof.hfalse q320 :)
   exact Classical.byContradiction q321)

def wedge (q : PP) (x y : ℝ) := max (exp (-q.y)*x-y) 0

private lemma imax {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (max a b)⁻¹ = min a⁻¹ b⁻¹ := by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 := max a b
                                     let q3 := q2⁻¹
                                     let q4 := min a⁻¹ b⁻¹
                                     let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                     let q7 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                     have q8 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q8
                                     let q10 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                     let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                                     have q12 := @Cash.Proof.aj ℝ q6 q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
                                     have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q9 q12
                                     have q14 := fun (q5 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q4) => @Cash.Proof.certify _ q6 _ _ _ _ q13 q5
                                     have q16 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q16
                                     let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                     let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                                     have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q17 (@Cash.Proof.ajs ℝ q6 q18 q19)
                                     have q21 := fun (q15 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q3) => Cash.Proof.certify _ _ _ _ q20 q15
                                     let q24 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                     let q25 := Cash.Proof.leaf ⟨0, 1, 0⟩ q24
                                     let q26 := Cash.Proof.pre b 1 Cash.Proof.eps
                                     let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ q26
                                     let q28 := Cash.Proof.node q25 q27
                                     have q29 := And.left (And.right (@Cash.Rules.max_rule ℝ q6 a b))
                                     have q30 := @Cash.Proof.cLeaf ℝ q6 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 b) q30
                                     let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
                                     let q33 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
                                     have q34 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q31 (@Cash.Proof.aj ℝ q6 q32 q33)
                                     have q35 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q34 q29
                                     have q36 := @Cash.Proof.cLeaf ℝ q6 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q37 := @Cash.Proof.cLeaf ℝ q6 q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q38 := Cash.Proof.both _ _ _ _ _ _ _ q36 q37 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                     let q39 := Cash.Proof.pre b⁻¹ 1 Cash.Proof.eps
                                     have q40 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q39)
                                     have q41 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q40 rfl
                                     have q42 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q39)
                                     have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 rfl
                                     let q44 := Cash.Proof.pre q2 1 q39
                                     let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
                                     let q46 := Cash.Proof.pre b 1 q39
                                     let q47 := Cash.Proof.leaf ⟨0, 1, 0⟩ q46
                                     have q48 := Cash.Proof.mulL _ _ _ _ _ _ q43 q41 (@Cash.Proof.ajs ℝ q6 q45 q47)
                                     have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q46) rfl
                                     have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q44) (@Eq.refl Bool true)
                                     let q52 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
                                     have q53 := @Cash.Proof.aj ℝ q6 q52 (Cash.Proof.leaf ⟨0, 1, 0⟩ q44)
                                     have q56 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q31 (@Cash.Proof.azl ℝ q6 q33)
                                     have q58 := fun (q55 : b = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q56 q55
                                     have q60 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q6 b) (@Cash.Proof.normAtom ℝ q6 b) (@Cash.Proof.normAtom ℝ q6 (b⁻¹))
                                     have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
                                     have q62 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 b) q60 q61
                                     have q63 := @Cash.Proof.cLeaf ℝ q6 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q64 := @Cash.Proof.normNeg ℝ _ (b * b⁻¹) q52 q47 q62 q63
                                     have q65 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q47
                                     have q66 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) q64 q65
                                     have q68 := fun (q59 : b * b⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q66 q59
                                     have q69 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 b))
                                     have q71 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                     have q72 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 b) q71 (@Cash.Proof.azr ℝ q6 q27)
                                     have q73 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q72 hb
                                     have q75 := fun (q70 : Cash.Proof.Holds Cash.Proof.Kind.eq q33) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q70 q73 q37)
                                     have q76 := Or.resolve_left (Or.imp q58 q68 (And.right (And.right q69))) q75
                                     have q77 := And.right (@Cash.Rules.min_rule ℝ q6 (a⁻¹) (b⁻¹))
                                     have q78 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q4 _ q19 _ (@Cash.Proof.normAtom ℝ q6 (b⁻¹)) q17 (@Cash.Proof.ajs ℝ _ _ q19)) (And.left q77)
                                     have q79 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q26)
                                     have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q79 rfl
                                     let q81 := Cash.Proof.pre q4 1 q26
                                     let q82 := Cash.Proof.leaf ⟨0, 1, 0⟩ q81
                                     have q83 := Cash.Proof.mulR _ _ _ _ _ _ q80 q61 (@Cash.Proof.ajs ℝ q6 q82 q52)
                                     have q84 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q76 (Cash.Proof.hmul _ _ _ _ _ q73 q78 q83) (@Cash.Proof.right0 ℝ _ q52 q82 _ _ _ (@Cash.Proof.left1 ℝ _ _ q47 q52 _ _
                                       (@Cash.Proof.cLeaf ℝ _ q46 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ q82))
                                     have q86 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q36
                                     have q87 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q86 (@Cash.Proof.azl ℝ q6 q25)
                                     have q89 := fun (q85 : q2 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q87 q85
                                     have q91 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.normAtom ℝ q6 q3)
                                     have q92 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q7)
                                     have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q92 rfl
                                     have q94 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q91 q93
                                     let q95 := Cash.Proof.pre q2 1 q7
                                     have q96 := @Cash.Proof.cLeaf ℝ q6 q95 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q97 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) (Cash.Proof.normNeg _ _ _ q94 q96) (@Cash.Proof.aj ℝ _ _ _)
                                     have q99 := fun (q90 : q2 * q2⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q97 q90
                                     have q100 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 q2))
                                     let q102 := Cash.Proof.pre a 1 Cash.Proof.eps
                                     have q103 := @Cash.Proof.cLeaf ℝ q6 q102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q104 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 a) q103
                                     let q105 := Cash.Proof.leaf ⟨0, 1, 0⟩ q102
                                     have q106 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q104 (@Cash.Proof.aj ℝ q6 q32 q105)
                                     have q107 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q106 (And.left (@Cash.Rules.max_rule ℝ q6 a b))
                                     have q108 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q102)
                                     have q109 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 a) q71 q108
                                     have q110 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q109 ha
                                     have q111 := @Cash.Proof.cLeaf ℝ q6 q102 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q112 := Cash.Proof.left1 _ _ _ _ _ q111 (@Cash.Proof.azr ℝ q6 q32)
                                     have q113 := @Cash.Proof.cLeaf ℝ q6 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q115 := fun (q101 : Cash.Proof.Holds Cash.Proof.Kind.eq q25) => have q114 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q101 (Cash.Proof.hadd _ _ _ _ _ q107 q110 q112) q113 :);
                                       (Cash.Proof.hfalse q114 :)
                                     have q116 := Or.resolve_left (Or.imp q89 q99 (And.right (And.right q100))) q115
                                     have q117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                     have q118 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q95) (@Eq.refl Bool true)
                                     let q119 := Cash.Proof.leaf ⟨1, 0, 0⟩ q95
                                     have q120 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q119
                                     have q121 := Cash.Proof.heqMul _ _ _ q116 (Cash.Proof.mulL _ _ _ _ _ _ q117 q118 q120)
                                     have q122 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q79 rfl
                                     have q123 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q10)
                                     have q124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q123 rfl
                                     let q125 := Cash.Proof.pre q2 1 q10
                                     let q126 := Cash.Proof.leaf ⟨0, 1, 0⟩ q125
                                     let q127 := Cash.Proof.leaf ⟨1, 0, 0⟩ q81
                                     have q128 := Cash.Proof.mulL _ _ _ _ _ _ q124 q122 (@Cash.Proof.ajs ℝ q6 q126 q127)
                                     have q129 := Cash.Proof.mulR _ _ _ _ _ _ q128 q48 (@Cash.Proof.ajs ℝ _ _ _)
                                     have q130 := @Cash.Proof.cLeaf ℝ q6 q125 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     let q131 := Cash.Proof.leaf ⟨1, 0, 0⟩ q125
                                     have q132 := @Cash.Proof.left1 ℝ _ q127 q126 q131 Cash.Proof.z q127 q130 (@Cash.Proof.azr ℝ q6 q127)
                                     let q133 := Cash.Proof.leaf ⟨0, 1, 0⟩ q95
                                     have q134 := Cash.Proof.right1 _ _ _ _ _ q132 (@Cash.Proof.aj ℝ q6 q133 q127)
                                     have q135 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q47 q45) (Cash.Proof.node q133 q127)
                                     have q136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q123 rfl
                                     have q137 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q92 rfl
                                     have q138 := @Cash.Proof.mulR ℝ _ q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) q32 q131 q133 (Cash.Proof.node q133 q131) q136 q137 (@Cash.Proof.ajs ℝ q6 q131 q133)
                                     have q146 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q102)
                                     have q147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q146 rfl
                                     have q148 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q102)
                                     have q149 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q148 rfl
                                     let q150 := Cash.Proof.pre q4 1 q102
                                     let q151 := Cash.Proof.pre q3 1 q102
                                     let q152 := Cash.Proof.leaf ⟨0, 1, 0⟩ q151
                                     have q153 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q150) q152
                                     have q156 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q104 (@Cash.Proof.azl ℝ q6 q105)
                                     have q158 := fun (q155 : a = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q156 q155
                                     have q160 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q6 a) (@Cash.Proof.normAtom ℝ q6 a) (@Cash.Proof.normAtom ℝ q6 (a⁻¹))
                                     let q161 := Cash.Proof.pre a⁻¹ 1 Cash.Proof.eps
                                     have q162 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q161)
                                     have q163 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q162 rfl
                                     have q164 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 a) q160 q163
                                     let q165 := Cash.Proof.pre a 1 q161
                                     have q166 := @Cash.Proof.cLeaf ℝ q6 q165 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q167 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) (Cash.Proof.normNeg _ _ _ q164 q166) (@Cash.Proof.aj ℝ _ _ _)
                                     have q169 := fun (q159 : a * a⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q167 q159
                                     have q170 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 a))
                                     have q173 := fun (q171 : Cash.Proof.Holds Cash.Proof.Kind.eq q105) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q171 q110 q111)
                                     have q174 := Or.resolve_left (Or.imp q158 q169 (And.right (And.right q170))) q173
                                     have q175 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q4 _ q19 _ (@Cash.Proof.normAtom ℝ q6 (a⁻¹)) q17 (@Cash.Proof.ajs ℝ _ _ q19)) (And.left (@Cash.Rules.min_rule ℝ q6
                                       (a⁻¹) (b⁻¹)))
                                     have q176 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q102)
                                     have q177 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q176 rfl
                                     let q178 := Cash.Proof.leaf ⟨0, 1, 0⟩ q150
                                     have q179 := @Cash.Proof.ajs ℝ q6 q178 (Cash.Proof.leaf ⟨1, 0, 0⟩ q165)
                                     have q180 := Cash.Proof.hmul _ _ _ _ _ q110 q175 (Cash.Proof.mulR _ _ _ _ _ _ q177 q163 q179)
                                     have q181 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q174 q180 (@Cash.Proof.left1 ℝ _ _ _ _ q178 _ (@Cash.Proof.right0 ℝ _ _ q178 _ _ q178 (@Cash.Proof.cLeaf ℝ _ q165 _ _ (@Eq.refl Bool true))
                                       (@Cash.Proof.azl ℝ _ q178)) (@Cash.Proof.aj ℝ _ _ q178))
                                     have q184 := fun (q182 : max a b = a) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ a q2 _ q25 _ (@Cash.Proof.normAtom ℝ q6 a) q86 (@Cash.Proof.ajs ℝ _ _ q25)) q182
                                     have q186 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 b) q86 (@Cash.Proof.ajs ℝ q6 q27 q25)
                                     have q188 := fun (q185 : max a b = b) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q186 q185
                                     have q189 := And.right (And.right (@Cash.Rules.max_rule ℝ q6 a b))
                                     have q193 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q24) rfl
                                     have q194 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q102) rfl
                                     have q195 := Cash.Proof.mulL _ _ _ _ _ _ q193 q194 (@Cash.Proof.aj ℝ q6 q32 q105)
                                     have q197 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q102)
                                     have q198 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q197 rfl
                                     have q199 := @Cash.Proof.mulL ℝ _ q32 q105 q18 q119 q152 (Cash.Proof.node q152 q119) q93 q198 (@Cash.Proof.ajs ℝ q6 q119 q152)
                                     have q200 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q151) (@Eq.refl Bool true)
                                     have q201 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q95) rfl
                                     let q202 := Cash.Proof.leaf ⟨1, 0, 0⟩ q151
                                     have q203 := Cash.Proof.mulL _ _ _ _ _ _ q200 q201 (@Cash.Proof.aj ℝ q6 q202 q133)
                                     have q210 := fun (q22 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7))) => have q139 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _
                                       (Cash.Proof.hadd _ _ _ _ _ q107 q110 q112) q22 q138 :); have q140 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q35 q78 q129) q139
                                       (Cash.Proof.left1 _ _ _ _ _ q134 q135) :); have q141 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q121 q140 (@Cash.Proof.both ℝ _ _ q119 _ _ _ q127 _ (@Cash.Proof.aj ℝ _ _ _)
                                       (@Cash.Proof.right0 ℝ _ q133 q127 q119 _ q127 q96 (@Cash.Proof.azl ℝ _ q127)) (@Cash.Proof.aj ℝ _ _ q127)) :); have q142 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q84 q141
                                       (@Cash.Proof.both ℝ _ _ q82 _ q127 _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.cLeaf ℝ _ q81 _ _
                                       (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) :); have q144 := (fun (q23 : Cash.Proof.Holds Cash.Proof.Kind.ge q28) => have q49 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q35 q23 q38) q48 :);
                                       have q54 := (Cash.Proof.heqMul _ _ _ q49 (Cash.Proof.mulL _ _ _ _ _ _ q50 q51 q53) :); have q143 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q54 q142 (@Cash.Proof.both ℝ _ q52 _ q47 q45 _ _ _ q63
                                       (@Cash.Proof.cLeaf ℝ _ q44 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q143 :) :); have q154 := (Cash.Proof.hmul _ _ _ _ _ q22 q110
                                       (Cash.Proof.mulL _ _ _ _ _ _ q147 q149 q153) :); have q208 := (fun (q145 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q32 q33)) => have q192 := (fun
                                       (q190 : Cash.Proof.Holds Cash.Proof.Kind.eq q28) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q28 _ _ q190 q145 (@Cash.Proof.both ℝ _ q25 q27 q32 q33 _ _ _ q113 q30
                                       (@Cash.Proof.azl ℝ q6 Cash.Proof.z))) :); have q196 := (Cash.Proof.heqMul _ _ _ (Or.resolve_right (Or.imp q184 q188 q189) q192) q195 :); have q204 := (Cash.Proof.heqMul _ _ _
                                       (Cash.Proof.heqMul _ _ _ q196 q199) q203 :); have q205 := (Cash.Proof.hadd _ _ _ _ _ q204 q121 (@Cash.Proof.right1 ℝ _ _ q119 _ q202 _ (@Cash.Proof.left1 ℝ _ q202 q133 q119 _ q202
                                       (@Cash.Proof.cLeaf ℝ _ q95 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q202)) (@Cash.Proof.aj ℝ _ _ q202)) :); have q206 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q181 q205
                                       (@Cash.Proof.both ℝ _ _ q178 _ q202 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.ajs ℝ _ q178 q202) (@Cash.Proof.azl ℝ _ _)) :);
                                       have q207 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q154 q206 (@Cash.Proof.both ℝ _ q152 _ q202 q178 _ _ _ (@Cash.Proof.cLeaf ℝ _ q151 _ _ (@Eq.refl Bool true))
                                       (@Cash.Proof.cLeaf ℝ _ q150 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q207 :) :);
                                       (Or.elim (@Cash.Proof.branchWeak ℝ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))) q144 q208 :)
                                     let q213 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
                                     have q215 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                     have q216 := Cash.Proof.normSub _ _ _ _ _ q91 q215 (@Cash.Proof.azr ℝ q6 q18)
                                     have q218 := fun (q214 : 0 < q2⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q216 q214
                                     have q221 := fun (q219 : q2 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q87 q219
                                     have q224 := fun (q222 : Cash.Proof.Holds Cash.Proof.Kind.ge q25) => have q223 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q222 (Cash.Proof.hadd _ _ _ _ _ q107 q110 q112) q113 :);
                                       (Cash.Proof.hfalse q223 :)
                                     have q225 := Or.resolve_right (Or.imp q218 q221 (And.left q100)) q224
                                     have q226 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q26)
                                     have q227 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q226 rfl
                                     have q228 := @Cash.Proof.ajs ℝ q6 q119 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 q26))
                                     have q229 := Cash.Proof.hmul _ _ _ _ _ q35 q225 (Cash.Proof.mulL _ _ _ _ _ _ q93 q227 q228)
                                     have q230 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q26)
                                     have q231 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q230 rfl
                                     have q232 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q26)
                                     have q233 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q232 rfl
                                     have q234 := @Cash.Proof.ajs ℝ q6 q82 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 q26))
                                     have q237 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q230 rfl
                                     have q238 := Cash.Proof.preR b _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q39)
                                     have q239 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q238 rfl
                                     have q240 := @Cash.Proof.mulL ℝ _ q11 q213 q27 q127 q47 (Cash.Proof.node q47 q127) q237 q239 (@Cash.Proof.ajs ℝ q6 q127 q47)
                                     let q247 := Cash.Proof.node q19 (Cash.Proof.leaf ⟨1, 0, 0⟩ q39)
                                     have q248 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q165) rfl
                                     have q249 := Cash.Proof.mulL _ _ _ _ _ _ q117 q248 (@Cash.Proof.aj ℝ _ _ _)
                                     have q250 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q146 rfl
                                     have q251 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q148 rfl
                                     have q252 := @Cash.Proof.mulL ℝ _ q19 q18 (Cash.Proof.leaf ⟨1, 0, 0⟩ q102) q178 q202 (Cash.Proof.node q202 q178) q250 q251 (@Cash.Proof.ajs ℝ q6 q178 q202)
                                     let q253 := Cash.Proof.node q202 q133
                                     have q254 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q202 q133) (@Cash.Proof.aj ℝ q6 q253 q178)
                                     have q255 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q253 q178)
                                     have q260 := fun (q258 : min a⁻¹ b⁻¹ = a⁻¹) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ q4 _ q19 _ (@Cash.Proof.normAtom ℝ q6 (a⁻¹)) q17 (@Cash.Proof.ajs ℝ _ _ q19)) q258
                                     have q262 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q39) q19
                                     have q263 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (b⁻¹)) q17 q262
                                     have q265 := fun (q261 : min a⁻¹ b⁻¹ = b⁻¹) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q263 q261
                                     have q267 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q10) rfl
                                     have q268 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q39) rfl
                                     have q269 := Cash.Proof.mulL _ _ _ _ _ _ q267 q268 (@Cash.Proof.aj ℝ q6 q11 q213)
                                     have q270 := @Cash.Proof.cLeaf ℝ q6 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q271 := Cash.Proof.both _ _ _ _ _ _ _ q16 q270 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                     have q275 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q161) rfl
                                     have q276 := @Cash.Proof.aj ℝ q6 q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q161)
                                     have q278 := Cash.Proof.preR a _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q161)
                                     have q279 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q278 rfl
                                     have q280 := Cash.Proof.mulL _ _ _ _ _ _ q147 q279 (@Cash.Proof.ajs ℝ _ _ _)
                                     have q282 := @Cash.Proof.cLeaf ℝ q6 q151 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q283 := Cash.Proof.both _ _ _ _ _ _ _ q282 q96 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                     have q287 := fun (q211 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q19 q18)) => have q235 := (Cash.Proof.hmul _ _ _ _ _ q211 q73 (Cash.Proof.mulL _ _ _ _ _ _ q231 q233 q234) :);
                                       have q236 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q235 q116 (@Cash.Proof.right1 ℝ _ _ q133 _ _ _ (@Cash.Proof.left0 ℝ _ _ q82 q133 _ _ (@Cash.Proof.aj ℝ _ _ q133) (@Cash.Proof.aj ℝ _ _ q82))
                                       (@Cash.Proof.aj ℝ _ _ _)) :); have q245 := (fun (q212 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.node q11 q213)) => have q241 := (Cash.Proof.heqMul _ _ _ (@Cash.Proof.heq ℝ _ _ _ q212 q78
                                       (@Cash.Proof.both ℝ _ q11 q213 q19 _ _ _ _ q16 (@Cash.Proof.cLeaf ℝ _ q39 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z))) q240 :);
                                       have q242 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q236 q241 (@Cash.Proof.both ℝ _ _ _ q47 q127 _ _ _ q65 (@Cash.Proof.left1 ℝ _ _ q82 q127 _ _ (@Cash.Proof.cLeaf ℝ _ q81 _ _
                                       (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q243 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.heqMul ℝ _ _ _ _ q76
                                       (@Cash.Proof.mulL ℝ _ _ q47 _ _ q52 _ q117 q50 (@Cash.Proof.aj ℝ _ _ q52))) q242 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ q52 _ q47 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
                                       (@Eq.refl Bool true)) q63 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ _)) :); have q244 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q229 q243
                                       (@Cash.Proof.both ℝ _ _ q119 _ q133 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q96 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q244 :) :);
                                       have q256 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q211 q110 q252) q116 (Cash.Proof.right1 _ _ _ _ _ q254 q255) :);
                                       have q257 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q174 q249) q256 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                       (@Cash.Proof.right0 ℝ _ q253 q178 _ _ _ (@Cash.Proof.aj ℝ _ _ q253) (@Cash.Proof.aj ℝ _ _ q178)) (@Cash.Proof.azl ℝ _ _)) :); have q285 := (fun (q246 : Cash.Proof.Holds Cash.Proof.Kind.gt q247) =>
                                       have q273 := (fun (q266 : Cash.Proof.Holds Cash.Proof.Kind.eq q247) => have q272 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q266 q269) q246 q271 :); (Cash.Proof.hfalse q272 :) :);
                                       have q274 := (Or.resolve_right (Or.imp q260 q265 (And.right q77)) q273 :); have q277 := (Cash.Proof.heqMul _ _ _ q274 (Cash.Proof.mulL _ _ _ _ _ _ q267 q275 q276) :);
                                       have q281 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q257 (Cash.Proof.heqMul _ _ _ q277 q280) (@Cash.Proof.both ℝ _ _ q178 _ _ q253 _ q253 (@Cash.Proof.left0 ℝ _ _ q253 _ _ q253 q166
                                       (@Cash.Proof.azl ℝ _ q253)) (@Cash.Proof.cLeaf ℝ _ q150 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q253)) :); have q284 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _
                                       (@Cash.Proof.hmul ℝ _ _ _ _ q18 _ q107 q225 q199) q281 q283 :); (Cash.Proof.hfalse q284 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q271) q245 q285 :)
                                     have q289 := fun (q1 : ¬q3 = q4) => Or.elim (Or.imp q14 q21 (Cash.Proof.neCases _ _ _ q1)) q210 q287
                                     exact Classical.byContradiction q289)

private lemma imin {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (min a b)⁻¹ = max a⁻¹ b⁻¹ := by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 := min a b
                                     let q3 := q2⁻¹
                                     let q4 := max a⁻¹ b⁻¹
                                     let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                     have q8 := fun (q5 : 0 < q2⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ q2 q2 _ _ (@Cash.Proof.normAtom ℝ _ q2)
                                       (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normAtom ℝ _ q3)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q5
                                     let q10 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                     have q11 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q11
                                     let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                                     have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q12 (@Cash.Proof.azl ℝ q6 q13)
                                     have q16 := fun (q9 : q2 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 q9
                                     have q17 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 q2))
                                     let q19 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                     let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
                                     have q22 := @Cash.Proof.cLeaf ℝ q6 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q22
                                     let q24 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                     let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
                                     let q26 := Cash.Proof.leaf ⟨0, 1, 0⟩ q19
                                     have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q23 (@Cash.Proof.aj ℝ q6 q25 q26)
                                     have q28 := fun (q21 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q4) => Cash.Proof.certify _ _ _ _ q27 q21
                                     have q30 := @Cash.Proof.cLeaf ℝ q6 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q30
                                     let q32 := Cash.Proof.leaf ⟨0, 1, 0⟩ q24
                                     have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q31 (@Cash.Proof.ajs ℝ q6 q20 q32)
                                     have q34 := fun (q29 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q3) => Cash.Proof.certify _ _ _ _ q33 q29
                                     have q38 := fun (q36 : max a⁻¹ b⁻¹ = a⁻¹) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ q4 _ q32 _ (@Cash.Proof.normAtom ℝ _ _) q31 (@Cash.Proof.ajs ℝ _ _ q32)) q36
                                     have q41 := fun (q39 : max a⁻¹ b⁻¹ = b⁻¹) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ q4 _ q32 _ (@Cash.Proof.normAtom ℝ _ _) q31 (@Cash.Proof.ajs ℝ _ _ q32)) q39
                                     have q42 := And.right (@Cash.Rules.max_rule ℝ q6 (a⁻¹) (b⁻¹))
                                     let q44 := Cash.Proof.pre a⁻¹ 1 Cash.Proof.eps
                                     let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
                                     have q46 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q24) rfl
                                     have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q44) rfl
                                     have q48 := @Cash.Proof.aj ℝ q6 q25 (Cash.Proof.leaf ⟨0, 1, 0⟩ q44)
                                     have q50 := Cash.Proof.preR a _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q44)
                                     have q51 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q50 rfl
                                     let q52 := Cash.Proof.pre a 1 Cash.Proof.eps
                                     have q53 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q52)
                                     have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
                                     let q55 := Cash.Proof.pre q4 1 q52
                                     let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
                                     let q57 := Cash.Proof.pre a 1 q44
                                     let q58 := Cash.Proof.leaf ⟨0, 1, 0⟩ q57
                                     have q59 := Cash.Proof.mulL _ _ _ _ _ _ q54 q51 (@Cash.Proof.ajs ℝ q6 q56 q58)
                                     have q60 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q57) rfl
                                     have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q55) (@Eq.refl Bool true)
                                     let q62 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
                                     let q63 := Cash.Proof.leaf ⟨0, 1, 0⟩ q55
                                     have q64 := Cash.Proof.mulL _ _ _ _ _ _ q60 q61 (@Cash.Proof.aj ℝ q6 q62 q63)
                                     have q68 := fun (q66 : q2 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q14 q66
                                     have q70 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.normAtom ℝ q6 q3)
                                     have q71 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q19)
                                     have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 rfl
                                     have q73 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q70 q72
                                     let q74 := Cash.Proof.pre q2 1 q19
                                     have q75 := @Cash.Proof.cLeaf ℝ q6 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q76 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) (Cash.Proof.normNeg _ _ _ q73 q75) (@Cash.Proof.aj ℝ _ _ _)
                                     have q78 := fun (q69 : q2 * q2⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q76 q69
                                     have q81 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) (Cash.Proof.normNeg _ _ _ q70 q22) (@Cash.Proof.azl ℝ q6 q26)
                                     have q83 := fun (q80 : q2⁻¹ ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q81 q80
                                     have q85 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                     let q86 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                                     have q87 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q85 (@Cash.Proof.azr ℝ q6 q86)
                                     have q89 := fun (q84 : 0 < q2) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q87 q84
                                     have q90 := And.left (And.right (@Cash.Rules.inv_rule ℝ q6 q2))
                                     have q92 := @Cash.Proof.cLeaf ℝ q6 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q95 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                     have q100 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q74) (@Eq.refl Bool true)
                                     let q101 := Cash.Proof.leaf ⟨1, 0, 0⟩ q74
                                     have q102 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q101
                                     have q104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q71 rfl
                                     have q105 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q24)
                                     have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q105 rfl
                                     let q107 := Cash.Proof.pre q2 1 q24
                                     let q108 := Cash.Proof.leaf ⟨1, 0, 0⟩ q107
                                     let q109 := Cash.Proof.leaf ⟨0, 1, 0⟩ q74
                                     have q110 := Cash.Proof.mulR _ _ _ _ _ _ q106 q104 (@Cash.Proof.ajs ℝ q6 q108 q109)
                                     have q114 := @Cash.Proof.cLeaf ℝ q6 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q115 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 a) q114
                                     let q116 := Cash.Proof.leaf ⟨0, 1, 0⟩ q52
                                     have q117 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q115 (@Cash.Proof.azl ℝ q6 q116)
                                     have q119 := fun (q113 : a = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q117 q113
                                     have q121 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q6 a) (@Cash.Proof.normAtom ℝ q6 a) (@Cash.Proof.normAtom ℝ q6 (a⁻¹))
                                     have q122 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q44)
                                     have q123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q122 rfl
                                     have q124 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 a) q121 q123
                                     have q125 := @Cash.Proof.cLeaf ℝ q6 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q126 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q58
                                     have q127 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) (Cash.Proof.normNeg _ _ _ q124 q125) q126
                                     have q129 := fun (q120 : a * a⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q127 q120
                                     have q130 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 a))
                                     have q132 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                     let q133 := Cash.Proof.leaf ⟨1, 0, 0⟩ q52
                                     have q134 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 a) q132 (@Cash.Proof.azr ℝ q6 q133)
                                     have q135 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q134 ha
                                     have q136 := @Cash.Proof.cLeaf ℝ q6 q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q138 := fun (q131 : Cash.Proof.Holds Cash.Proof.Kind.eq q116) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q131 q135 q136)
                                     have q139 := Or.resolve_left (Or.imp q119 q129 (And.right (And.right q130))) q138
                                     have q140 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ a q2 q133 q13 _ (@Cash.Proof.normAtom ℝ q6 a) q12 (@Cash.Proof.ajs ℝ _ q133 q13)) (And.left
                                       (@Cash.Rules.min_rule ℝ q6 a b))
                                     have q141 := @Cash.Proof.cLeaf ℝ q6 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q142 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (a⁻¹)) q141
                                     have q143 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q142 q48
                                     have q144 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q143 (And.left (@Cash.Rules.max_rule ℝ q6 (a⁻¹) (b⁻¹)))
                                     have q145 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q105 rfl
                                     have q146 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q52)
                                     have q147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q146 rfl
                                     let q148 := Cash.Proof.leaf ⟨0, 1, 0⟩ q107
                                     have q149 := Cash.Proof.mulL _ _ _ _ _ _ q145 q147 (@Cash.Proof.ajs ℝ q6 q148 q56)
                                     have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q122 rfl
                                     have q151 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q44)
                                     have q152 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q151 rfl
                                     let q153 := Cash.Proof.pre q2 1 q44
                                     let q154 := Cash.Proof.leaf ⟨1, 0, 0⟩ q153
                                     have q155 := Cash.Proof.mulL _ _ _ _ _ _ q152 q150 (@Cash.Proof.ajs ℝ q6 q154 q58)
                                     let q156 := Cash.Proof.node q56 q148
                                     have q157 := @Cash.Proof.ajs ℝ q6 q156 (Cash.Proof.node q58 q154)
                                     have q158 := Cash.Proof.hmul _ _ _ _ _ q140 q144 (Cash.Proof.mulR _ _ _ _ _ _ q149 q155 q157)
                                     have q159 := @Cash.Proof.aLeaf ℝ q6 q57 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                     let q160 := Cash.Proof.leaf ⟨0, 2, 0⟩ q57
                                     have q161 := Cash.Proof.right0 _ _ _ _ _ q159 (@Cash.Proof.aj ℝ q6 q160 q154)
                                     let q162 := Cash.Proof.node q160 q154
                                     have q163 := Cash.Proof.right0 _ _ _ _ _ q161 (@Cash.Proof.aj ℝ q6 q162 q156)
                                     have q164 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q162 q156)
                                     have q165 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q139 q158 (Cash.Proof.left1 _ _ _ _ _ q163 q164)
                                     have q167 := Cash.Proof.normSub _ _ _ _ _ q121 q85 (@Cash.Proof.azr ℝ q6 q45)
                                     have q169 := fun (q166 : 0 < a⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q167 q166
                                     have q172 := fun (q170 : a ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q117 q170
                                     have q175 := fun (q173 : Cash.Proof.Holds Cash.Proof.Kind.ge q116) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q173 q135 q136)
                                     have q176 := Or.resolve_right (Or.imp q169 q172 (And.left q130)) q175
                                     have q177 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q151 rfl
                                     let q178 := Cash.Proof.leaf ⟨0, 1, 0⟩ q153
                                     have q179 := Cash.Proof.mulL _ _ _ _ _ _ q177 q123 (@Cash.Proof.ajs ℝ q6 q178 q62)
                                     have q180 := @Cash.Proof.aLeaf ℝ q6 q57 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q181 := @Cash.Proof.cLeaf ℝ q6 q153 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q182 := @Cash.Proof.both ℝ _ q160 q154 q62 q178 q58 Cash.Proof.z q58 q180 q181 (@Cash.Proof.azr ℝ q6 q58)
                                     have q183 := @Cash.Proof.left0 ℝ _ q162 q156 (Cash.Proof.node q62 q178) q58 (Cash.Proof.node q58 q156) q182 (@Cash.Proof.aj ℝ q6 q58 q156)
                                     have q184 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q58 q156)
                                     have q185 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q165 (Cash.Proof.hmul _ _ _ _ _ q140 q176 q179) (Cash.Proof.left1 _ _ _ _ _ q183 q184)
                                     have q186 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q187 := @Cash.Proof.cLeaf ℝ q6 q107 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q188 := @Cash.Proof.right1 ℝ _ q56 q148 q108 Cash.Proof.z q56 q187 (@Cash.Proof.azr ℝ q6 q56)
                                     let q189 := Cash.Proof.node q58 q56
                                     have q190 := @Cash.Proof.right1 ℝ _ q58 q156 q108 q56 q189 q188 (@Cash.Proof.aj ℝ q6 q58 q56)
                                     have q191 := Cash.Proof.both _ _ _ _ _ _ _ q186 q190 (@Cash.Proof.azl ℝ q6 q189)
                                     have q193 := @Cash.Proof.cLeaf ℝ q6 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q194 := Cash.Proof.both _ _ _ _ _ _ _ q125 q193 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                     let q198 := Cash.Proof.pre b⁻¹ 1 Cash.Proof.eps
                                     let q199 := Cash.Proof.leaf ⟨1, 0, 0⟩ q198
                                     have q200 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q198) rfl
                                     have q201 := @Cash.Proof.aj ℝ q6 q25 (Cash.Proof.leaf ⟨0, 1, 0⟩ q198)
                                     have q203 := Cash.Proof.preR b _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q198)
                                     have q204 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q203 rfl
                                     let q205 := Cash.Proof.pre b 1 Cash.Proof.eps
                                     have q206 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q205)
                                     have q207 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q206 rfl
                                     let q208 := Cash.Proof.pre q4 1 q205
                                     let q209 := Cash.Proof.leaf ⟨1, 0, 0⟩ q208
                                     let q210 := Cash.Proof.pre b 1 q198
                                     let q211 := Cash.Proof.leaf ⟨0, 1, 0⟩ q210
                                     have q212 := Cash.Proof.mulL _ _ _ _ _ _ q207 q204 (@Cash.Proof.ajs ℝ q6 q209 q211)
                                     have q213 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q210) rfl
                                     have q214 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q208) (@Eq.refl Bool true)
                                     let q215 := Cash.Proof.leaf ⟨1, 0, 0⟩ q210
                                     have q216 := @Cash.Proof.aj ℝ q6 q215 (Cash.Proof.leaf ⟨0, 1, 0⟩ q208)
                                     have q219 := @Cash.Proof.cLeaf ℝ q6 q205 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q220 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 b) q219
                                     let q221 := Cash.Proof.leaf ⟨0, 1, 0⟩ q205
                                     have q222 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q220 (@Cash.Proof.azl ℝ q6 q221)
                                     have q224 := fun (q218 : b = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q222 q218
                                     have q226 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q6 b) (@Cash.Proof.normAtom ℝ q6 b) (@Cash.Proof.normAtom ℝ q6 (b⁻¹))
                                     have q227 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q198)
                                     have q228 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q227 rfl
                                     have q229 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 b) q226 q228
                                     have q230 := @Cash.Proof.cLeaf ℝ q6 q210 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q231 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q211
                                     have q232 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) (Cash.Proof.normNeg _ _ _ q229 q230) q231
                                     have q234 := fun (q225 : b * b⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q232 q225
                                     have q235 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 b))
                                     let q237 := Cash.Proof.leaf ⟨1, 0, 0⟩ q205
                                     have q238 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 b) q132 (@Cash.Proof.azr ℝ q6 q237)
                                     have q239 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q238 hb
                                     have q240 := @Cash.Proof.cLeaf ℝ q6 q205 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q242 := fun (q236 : Cash.Proof.Holds Cash.Proof.Kind.eq q221) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q236 q239 q240)
                                     have q243 := Or.resolve_left (Or.imp q224 q234 (And.right (And.right q235))) q242
                                     have q245 := And.left (And.right (@Cash.Rules.min_rule ℝ q6 a b))
                                     have q246 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ b q2 q237 q13 _ (@Cash.Proof.normAtom ℝ q6 b) q12 (@Cash.Proof.ajs ℝ _ q237 q13)) q245
                                     have q248 := Cash.Proof.normSub _ _ _ _ _ q226 q85 (@Cash.Proof.azr ℝ q6 q199)
                                     have q250 := fun (q247 : 0 < b⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q248 q247
                                     have q253 := fun (q251 : b ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q222 q251
                                     have q256 := fun (q254 : Cash.Proof.Holds Cash.Proof.Kind.ge q221) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q254 q239 q240)
                                     have q257 := Or.resolve_right (Or.imp q250 q253 (And.left q235)) q256
                                     have q258 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q198)
                                     have q259 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q258 rfl
                                     let q260 := Cash.Proof.pre q2 1 q198
                                     let q261 := Cash.Proof.leaf ⟨0, 1, 0⟩ q260
                                     have q262 := Cash.Proof.mulL _ _ _ _ _ _ q259 q228 (@Cash.Proof.ajs ℝ q6 q261 q215)
                                     have q263 := @Cash.Proof.cLeaf ℝ q6 q198 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q264 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (b⁻¹)) q263
                                     have q265 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q264 q201
                                     have q266 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q265 (And.left q42)
                                     have q267 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q205)
                                     have q268 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q267 rfl
                                     let q269 := Cash.Proof.node q209 q148
                                     have q270 := @Cash.Proof.mulL ℝ _ q13 q237 q25 q148 q209 q269 q145 q268 (@Cash.Proof.ajs ℝ q6 q148 q209)
                                     have q271 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q258 rfl
                                     have q272 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q227 rfl
                                     let q273 := Cash.Proof.leaf ⟨1, 0, 0⟩ q260
                                     have q274 := Cash.Proof.mulL _ _ _ _ _ _ q271 q272 (@Cash.Proof.ajs ℝ q6 q273 q211)
                                     let q275 := Cash.Proof.node q211 q273
                                     have q276 := Cash.Proof.mulR _ _ _ _ _ _ q270 q274 (@Cash.Proof.ajs ℝ q6 q269 q275)
                                     have q277 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q246 q257 q262) (Cash.Proof.hmul _ _ _ _ _ q246 q266 q276) (@Cash.Proof.right0 ℝ _ q275 q269 _ _ q269
                                       (@Cash.Proof.both ℝ _ q215 q261 q211 q273 _ _ _ q230 (@Cash.Proof.cLeaf ℝ _ q260 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ q269))
                                     have q286 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q105 rfl
                                     let q287 := Cash.Proof.node q101 q148
                                     have q288 := @Cash.Proof.mulR ℝ _ q32 q20 q86 q148 q101 q287 q286 q72 (@Cash.Proof.ajs ℝ q6 q148 q101)
                                     have q290 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q258 rfl
                                     have q291 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q227 rfl
                                     have q292 := @Cash.Proof.mulL ℝ _ q86 q221 q199 q273 q211 q275 q290 q291 (@Cash.Proof.ajs ℝ q6 q273 q211)
                                     have q293 := Cash.Proof.both _ _ _ _ _ _ _ q11 q240 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                     have q297 := @Cash.Proof.cLeaf ℝ q6 q260 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q298 := @Cash.Proof.both ℝ _ q261 q108 q273 q148 Cash.Proof.z Cash.Proof.z Cash.Proof.z q297 q187 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                     have q299 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q258 rfl
                                     have q300 := @Cash.Proof.mulR ℝ _ q25 (Cash.Proof.leaf ⟨0, 1, 0⟩ q198) q86 q108 q261 (Cash.Proof.node q261 q108) q106 q299 (@Cash.Proof.ajs ℝ q6 q108 q261)
                                     let q305 := Cash.Proof.node q13 q237
                                     have q308 := fun (q306 : min a b = a) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ a q2 q133 q13 _ (@Cash.Proof.normAtom ℝ q6 a) q12 (@Cash.Proof.ajs ℝ _ q133 q13)) q306
                                     have q310 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 b) q12 (@Cash.Proof.ajs ℝ q6 q237 q13)
                                     have q312 := fun (q309 : min a b = b) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q310 q309
                                     have q313 := And.right (And.right (@Cash.Rules.min_rule ℝ q6 a b))
                                     have q315 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q10) rfl
                                     have q316 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q205) rfl
                                     have q317 := Cash.Proof.mulL _ _ _ _ _ _ q315 q316 (@Cash.Proof.aj ℝ q6 q86 q221)
                                     have q321 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q52)
                                     have q322 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q321 rfl
                                     have q323 := @Cash.Proof.ajs ℝ q6 q101 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 q52))
                                     have q326 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q105 rfl
                                     have q327 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q146 rfl
                                     let q328 := Cash.Proof.node q63 q108
                                     have q329 := @Cash.Proof.mulL ℝ _ q13 q133 q32 q108 q63 q328 q326 q327 (@Cash.Proof.ajs ℝ q6 q108 q63)
                                     have q330 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q71 rfl
                                     have q331 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q321 rfl
                                     let q332 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 q52)
                                     have q333 := Cash.Proof.mulL _ _ _ _ _ _ q330 q331 (@Cash.Proof.ajs ℝ q6 q109 q332)
                                     let q334 := Cash.Proof.node q332 q109
                                     have q335 := Cash.Proof.mulR _ _ _ _ _ _ q329 q333 (@Cash.Proof.ajs ℝ q6 q328 q334)
                                     have q336 := @Cash.Proof.cLeaf ℝ q6 q107 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q337 := @Cash.Proof.right1 ℝ _ q63 q108 q148 Cash.Proof.z q63 q336 (@Cash.Proof.azr ℝ q6 q63)
                                     have q338 := @Cash.Proof.right1 ℝ _ q332 q109 q101 Cash.Proof.z q332 q75 (@Cash.Proof.azr ℝ q6 q332)
                                     let q339 := Cash.Proof.node q62 q332
                                     have q340 := @Cash.Proof.left1 ℝ _ q62 q101 q334 q332 q339 q338 (@Cash.Proof.aj ℝ q6 q62 q332)
                                     have q341 := Cash.Proof.both _ _ _ _ _ _ _ q340 q337 (@Cash.Proof.aj ℝ q6 q339 q63)
                                     let q342 := Cash.Proof.node q339 q63
                                     have q343 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q342
                                     have q345 := @Cash.Proof.left0 ℝ _ q62 q332 q58 Cash.Proof.z q332 q125 (@Cash.Proof.azl ℝ q6 q332)
                                     have q346 := @Cash.Proof.both ℝ _ q339 q63 q58 q56 q332 Cash.Proof.z q332 q345 q193 (@Cash.Proof.azr ℝ q6 q332)
                                     have q347 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q332
                                     have q348 := @Cash.Proof.left1 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q342 q189 q332 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q332) q346 q347
                                     have q350 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q351 := Cash.Proof.both _ _ _ _ _ _ _ q350 (@Cash.Proof.ajs ℝ q6 q109 q332) (@Cash.Proof.azl ℝ q6 q334)
                                     have q361 := Cash.Proof.both _ _ _ _ _ _ _ q11 q136 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                     have q367 := fun (q359 : Cash.Proof.Holds Cash.Proof.Kind.ge q13) => have q363 := (fun (q360 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q13 q133)) =>
                                       have q362 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.heqMul ℝ _ _ _ _ q360 (@Cash.Proof.mulL ℝ _ q13 q133 _ q86 q116 _ q315 (@Cash.Proof.mLeaf ℝ _ q52 _ q52 _ _ _
                                       (@Cash.Proof.epsR ℝ q6 q52) (@Eq.refl Bool true)) (@Cash.Proof.aj ℝ _ q86 q116))) (@Cash.Proof.hadd ℝ _ _ _ q13 q133 _ q359 q135 (@Cash.Proof.aj ℝ _ q13 q133)) q361 :); (Cash.Proof.hfalse q362 :) :);
                                       have q364 := (Cash.Proof.heqMul _ _ _ (Or.resolve_left (Or.imp q308 q312 q313) q363) q317 :); have q365 := (Cash.Proof.hadd _ _ _ _ _ q359 q239 (@Cash.Proof.aj ℝ q6 q13 q237) :);
                                       have q366 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q364 q365 q293 :); (Cash.Proof.hfalse q366 :)
                                     have q368 := fun (q1 : ¬q3 = q4) => have q358 := (fun (q18 : Cash.Proof.Holds Cash.Proof.Kind.gt q20) => have q94 := (fun (q91 : Cash.Proof.Holds Cash.Proof.Kind.ge q26) => Cash.Proof.hfalse
                                       (Cash.Proof.hadd _ _ _ _ _ q91 q18 q92) :); have q97 := (fun (q79 : Cash.Proof.Holds Cash.Proof.Kind.eq q13) => have q96 := (Cash.Proof.hadd _ _ _ _ _ q79 (Or.resolve_left
                                       (Or.imp q83 q89 q90) q94) q95 :); (Cash.Proof.hfalse q96 :) :); have q98 := (Or.resolve_left (Or.imp q68 q78 (And.right (And.right q17))) q97 :); have q103 := (Cash.Proof.heqMul _ _ _ q98
                                       (Cash.Proof.mulL _ _ _ _ _ _ q99 q100 q102) :); have q282 := (fun (q35 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q25 q26)) => have q111 := (Cash.Proof.hmul _ _ _ _ _ (Or.resolve_left
                                       (Or.imp q83 q89 q90) q94) q35 q110 :); have q112 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q103 q111 (@Cash.Proof.left1 ℝ _ _ q101 _ q108 _ (@Cash.Proof.right0 ℝ _ q109 q108 q101 _ q108 q75
                                       (@Cash.Proof.azl ℝ _ q108)) (@Cash.Proof.aj ℝ _ _ q108)) :); have q192 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q112 q185 q191 :); have q196 := (fun
                                       (q43 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q32 q45)) => have q49 := (Cash.Proof.heqMul _ _ _ q43 (Cash.Proof.mulL _ _ _ _ _ _ q46 q47 q48) :); have q65 := (Cash.Proof.heqMul _ _ _
                                       (Cash.Proof.heqMul _ _ _ q49 q59) q64 :); have q195 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q65 q192 q194 :); (Cash.Proof.hfalse q195 :) :);
                                       have q244 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q243 q112 (@Cash.Proof.right0 ℝ _ _ q108 _ q211 _ (@Cash.Proof.left0 ℝ _ _ q211 _ _ q211 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                       (@Cash.Proof.azl ℝ _ q211)) (@Cash.Proof.aj ℝ _ q211 q108)) :); have q278 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q244 q277 (@Cash.Proof.left1 ℝ _ q211 q108 q269 q209 _
                                       (@Cash.Proof.right1 ℝ _ q209 q148 q108 _ q209 q187 (@Cash.Proof.azr ℝ _ q209)) (@Cash.Proof.aj ℝ _ q211 q209)) :); have q280 := (fun (q197 : Cash.Proof.Holds Cash.Proof.Kind.eq
                                       (Cash.Proof.node q32 q199)) => have q202 := (Cash.Proof.heqMul _ _ _ q197 (Cash.Proof.mulL _ _ _ _ _ _ q46 q200 q201) :); have q217 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q202 q212)
                                       (Cash.Proof.mulL _ _ _ _ _ _ q213 q214 q216) :); have q279 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q217 q278 (@Cash.Proof.both ℝ _ q215 _ q211 q209 _ _ _ q230 (@Cash.Proof.cLeaf ℝ _ q208 _ _
                                       (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q279 :) :); (Or.elim (Or.imp q38 q41 (And.right q42)) q196 q280 :) :); have q285 := (Cash.Proof.hadd _ _ _ _ _
                                       (@Cash.Proof.heqMul ℝ _ _ _ _ q243 (@Cash.Proof.mulL ℝ _ _ q211 _ _ q215 _ q99 q213 (@Cash.Proof.aj ℝ _ _ q215))) q98 (@Cash.Proof.right0 ℝ _ _ q109 _ q215 _ (@Cash.Proof.left0 ℝ _ _ q215 _ _ q215 q186
                                       (@Cash.Proof.azl ℝ _ q215)) (@Cash.Proof.aj ℝ _ q215 q109)) :); have q301 := (Cash.Proof.hmul _ _ _ _ _ (Or.resolve_left (Or.imp q83 q89 q90) q94) q266 q300 :); have q356 := (fun
                                       (q283 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q32 q20)) => have q289 := (Cash.Proof.hmul _ _ _ _ _ (Or.resolve_left (Or.imp q83 q89 q90) q94) q283 q288 :); have q303 := (fun
                                       (q284 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.node q86 q221)) => have q294 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q284 q246 q293) q292 :);
                                       have q295 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q289 q294 (@Cash.Proof.ajs ℝ q6 q287 q275) :); have q296 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q285 q295
                                       (@Cash.Proof.both ℝ _ q215 q109 q275 q287 q273 q148 _ (@Cash.Proof.right0 ℝ _ q211 q273 q215 _ q273 q230 (@Cash.Proof.azl ℝ _ q273)) (@Cash.Proof.right0 ℝ _ q101 q148 q109 _ q148
                                       (@Cash.Proof.cLeaf ℝ _ q74 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q148)) (@Cash.Proof.aj ℝ _ q273 q148)) :);
                                       have q302 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q301 q296 q298 :); (Cash.Proof.hfalse q302 :) :); have q325 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                                       (@Cash.Proof.heqMul ℝ _ _ _ _ q139 (@Cash.Proof.mulL ℝ _ _ q58 _ _ q62 _ q99 q60 (@Cash.Proof.aj ℝ _ _ q62))) q289 (@Cash.Proof.left1 ℝ _ _ q62 q287 _ _ (@Cash.Proof.right0 ℝ _ q101 q148 q62 _ _
                                       (@Cash.Proof.aj ℝ _ q62 q101) (@Cash.Proof.aj ℝ _ _ q148)) (@Cash.Proof.aj ℝ _ _ _)) :); have q344 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q325
                                       (Cash.Proof.hmul _ _ _ _ _ q140 q283 q335) (Cash.Proof.left1 _ _ _ _ _ q341 q343) :); have q349 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q344
                                       (@Cash.Proof.hmul ℝ _ _ _ q133 _ q189 q135 q144 (@Cash.Proof.mulR ℝ _ q25 _ q133 q56 q58 q189 q147 q150 (@Cash.Proof.ajs ℝ q6 q56 q58))) q348 :);
                                       have q352 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q98 q349 q351 :); have q354 := (fun (q304 : Cash.Proof.Holds Cash.Proof.Kind.gt q305) => have q319 := (fun
                                       (q314 : Cash.Proof.Holds Cash.Proof.Kind.eq q305) => have q318 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q314 q317) q304 q293 :); (Cash.Proof.hfalse q318 :) :);
                                       have q320 := (Cash.Proof.heqMul _ _ _ (Or.resolve_right (Or.imp q308 q312 q313) q319) (@Cash.Proof.mulL ℝ _ q13 q133 _ q86 q116 _ q315 (@Cash.Proof.mLeaf ℝ _ q52 _ q52 _ _ _ (@Cash.Proof.epsR ℝ q6 q52)
                                       (@Eq.refl Bool true)) (@Cash.Proof.aj ℝ _ q86 q116)) :); have q324 := (Cash.Proof.heqMul _ _ _ q320 (Cash.Proof.mulL _ _ _ _ _ _ q72 q322 q323) :);
                                       have q353 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q324 q352 (@Cash.Proof.both ℝ _ _ q101 q332 q109 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q75
                                       (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q353 :) :); (Or.elim (@Cash.Proof.branchWeak ℝ _ _ _ (@Cash.Proof.both ℝ _ q86 q221 q13 q237 _ _ _ q11 q240
                                       (@Cash.Proof.azl ℝ q6 Cash.Proof.z))) q303 q354 :) :); (Or.elim (Or.imp q28 q34 (Cash.Proof.neCases _ _ _ q1)) q282 q356 :) :); (Or.elim (Or.imp q8 q16 (And.left q17)) q358 q367 :)
                                     exact Classical.byContradiction q368)

lemma corners_wedge (q : PP) (A B : Band) :
    corners A B (wedge q) = -A.overlapMu B (exp q.y) := by
  rw [Band.overlapMu, imax (mul_pos (exp_pos _) A.pos) B.pos,
    imin (mul_pos (exp_pos _) A.pos') B.pos',mul_inv,mul_inv,← exp_neg]
  change _ = - max 0 (min (exp (-q.y)*u A) (u B) - max (exp (-q.y)*v A) (v B))
  have le := mul_lt_mul_of_pos_left (vu A) (exp_pos (-q.y))
  (set_option backward.isDefEq.respectTransparency false in
   let qq2 := rexp (-PP.y q)
   let qq3 := qq2 * u A
   let qq4 := min qq3 (u B)
   let qq5 := qq2 * v A
   let qq6 := max qq5 (v B)
   let qq7 := qq4 - qq6
   let qq8 := max 0 qq7
   let qq9 := -qq8
   let qq11 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let qq12 := qq3 - u B
   let qq13 := max qq12 0
   let qq14 := qq5 - u B
   let qq15 := max qq14 0
   let qq16 := Cash.Proof.pre qq15 1 Cash.Proof.eps
   have qq17 := @Cash.Proof.cLeaf ℝ qq11 qq16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq15) qq17
   let qq19 := Cash.Proof.pre qq13 1 Cash.Proof.eps
   let qq20 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq19
   let qq21 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq16
   have qq22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq13) qq18 (@Cash.Proof.ajs ℝ qq11 qq20 qq21)
   let qq23 := qq3 - v B
   let qq24 := max qq23 0
   let qq25 := Cash.Proof.pre qq24 1 Cash.Proof.eps
   have qq26 := @Cash.Proof.cLeaf ℝ qq11 qq25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq24) qq26
   let qq28 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq25
   let qq29 := Cash.Proof.node qq28 qq21
   have qq30 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq21 qq28) (@Cash.Proof.aj ℝ qq11 qq29 qq20)
   have qq31 := @Cash.Proof.normSub _ qq11 (wedge q (u A) (u B) - qq15) _ _ _ _ qq22 qq27 qq30
   let qq32 := qq5 - v B
   let qq33 := max qq32 0
   let qq34 := Cash.Proof.pre qq33 1 Cash.Proof.eps
   let qq35 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq34
   have qq36 := @Cash.Proof.aj ℝ qq11 qq29 (Cash.Proof.node qq20 qq35)
   have qq37 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq20 qq35) qq36
   let qq38 := wedge q (u A) (u B) - wedge q (v A) (u B)
   have qq39 := Cash.Proof.normAdd (qq38 - qq24) _ _ _ _ qq31 (@Cash.Proof.normAtom ℝ qq11 qq33) qq37
   have qq40 := @Cash.Proof.cLeaf ℝ qq11 qq25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq41 := @Cash.Proof.cLeaf ℝ qq11 qq16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq42 := Cash.Proof.both _ _ _ _ _ _ _ qq40 qq41 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
   have qq43 := @Cash.Proof.cLeaf ℝ qq11 qq19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq44 := @Cash.Proof.cLeaf ℝ qq11 qq34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq45 := Cash.Proof.both _ _ _ _ _ _ _ qq43 qq44 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
   have qq46 := Cash.Proof.both _ _ _ _ _ _ _ qq42 qq45 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
   let qq47 := qq38 - wedge q (u A) (v B) + qq33
   let qq48 := Cash.Proof.pre qq8 1 Cash.Proof.eps
   have qq49 := @Cash.Proof.cLeaf ℝ qq11 qq48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq50 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq8) qq49
   let qq51 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq48
   let qq52 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq34
   let qq53 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq19
   let qq54 := Cash.Proof.node qq52 qq51
   have qq55 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq51 qq52) (@Cash.Proof.aj ℝ qq11 qq53 qq54)
   let qq56 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq25
   let qq57 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq16
   let qq58 := Cash.Proof.node qq56 qq57
   let qq59 := Cash.Proof.node qq53 qq54
   have qq60 := Cash.Proof.right1 _ _ _ _ _ qq55 (@Cash.Proof.aj ℝ qq11 qq58 qq59)
   have qq61 := Cash.Proof.normSub _ _ _ _ _ qq50 (Cash.Proof.normNeg qq47 _ _ qq39 qq46) qq60
   have qq62 := fun (qq10 : Cash.Proof.cmp Cash.Proof.Kind.gt (corners A B (wedge q)) qq9) => Cash.Proof.certify _ _ _ _ qq61 qq10
   have qq64 := @Cash.Proof.cLeaf ℝ qq11 qq48 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq65 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq48
   let qq66 := Cash.Proof.node qq35 qq65
   have qq67 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq35 qq65) (@Cash.Proof.aj ℝ qq11 qq20 qq66)
   let qq68 := Cash.Proof.node qq20 qq66
   have qq69 := Cash.Proof.left1 _ _ _ _ _ qq67 (@Cash.Proof.aj ℝ qq11 qq29 qq68)
   have qq70 := Cash.Proof.normSub qq47 _ _ _ _ qq39 (Cash.Proof.normNeg _ _ _ qq50 qq64) qq69
   have qq71 := fun (qq63 : Cash.Proof.cmp Cash.Proof.Kind.gt qq9 (corners A B (wedge q))) => Cash.Proof.certify _ _ _ _ qq70 qq63
   have qq74 := @Cash.Proof.epsL ℝ qq11 (Cash.Proof.pre (u A) 1 Cash.Proof.eps)
   have qq75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq2 _ _ _ 1 qq74) rfl
   have qq76 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq2) (@Cash.Proof.normAtom ℝ qq11 (u A)) qq75
   let qq77 := Cash.Proof.pre qq4 1 Cash.Proof.eps
   have qq78 := @Cash.Proof.cLeaf ℝ qq11 qq77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq79 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq4) qq78
   let qq80 := Cash.Proof.pre qq2 1 (Cash.Proof.pre (u A) 1 Cash.Proof.eps)
   let qq81 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq80
   let qq82 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq77
   have qq83 := Cash.Proof.normSub _ _ _ _ _ qq76 qq79 (@Cash.Proof.ajs ℝ qq11 qq81 qq82)
   have qq85 := fun (qq73 : min qq3 (u B) = qq3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq83 qq73
   have qq88 := fun (qq86 : min qq3 (u B) = u B) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ qq4 _ qq82 _ (@Cash.Proof.normAtom ℝ _ _) qq79 (@Cash.Proof.ajs ℝ _ _ qq82)) qq86
   have qq89 := And.right (@Cash.Rules.min_rule ℝ qq11 qq3 (u B))
   have qq91 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq11) (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
   have qq92 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq33) qq91 (@Cash.Proof.azr ℝ qq11 qq35)
   have qq93 := And.left (And.right (@Cash.Rules.max_rule ℝ qq11 qq32 0))
   have qq94 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq92 qq93
   let qq96 := max qq14 0
   have qq97 := @Cash.Proof.epsL ℝ qq11 (Cash.Proof.pre (v A) 1 Cash.Proof.eps)
   have qq98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq2 _ _ _ 1 qq97) rfl
   have qq99 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq2) (@Cash.Proof.normAtom ℝ qq11 (v A)) qq98
   let qq100 := Cash.Proof.pre (u B) 1 Cash.Proof.eps
   have qq101 := @Cash.Proof.cLeaf ℝ qq11 qq100 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq102 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq11 (u B)) qq101
   have qq103 := Cash.Proof.normSub _ _ _ _ _ qq99 qq102 (@Cash.Proof.aj ℝ _ _ _)
   have qq104 := Cash.Proof.normSub _ _ _ _ _ qq103 qq18 (@Cash.Proof.left0 ℝ _ _ _ qq21 _ _ (@Cash.Proof.aj ℝ _ _ qq21) (@Cash.Proof.aj ℝ _ _ _))
   have qq106 := fun (qq95 : qq96 = qq14) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq104 qq95
   have qq108 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq11) qq18 (@Cash.Proof.azl ℝ qq11 qq21)
   have qq110 := fun (qq107 : qq96 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq108 qq107
   have qq111 := And.right (And.right (@Cash.Rules.max_rule ℝ qq11 qq14 0))
   let qq113 := Cash.Proof.pre qq2 1 (Cash.Proof.pre (v A) 1 Cash.Proof.eps)
   let qq114 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq113
   let qq115 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq100
   let qq116 := Cash.Proof.node (Cash.Proof.node qq114 qq21) qq115
   have qq117 := @Cash.Proof.cLeaf ℝ qq11 qq113 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq118 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq113
   have qq119 := @Cash.Proof.normNeg ℝ _ qq5 qq114 qq118 qq99 qq117
   have qq120 := Cash.Proof.normSub _ _ _ _ _ qq76 qq119 (@Cash.Proof.ajs ℝ qq11 qq81 qq118)
   have qq121 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq120 le
   have qq122 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq15) qq91 (@Cash.Proof.azr ℝ qq11 qq57)
   have qq123 := And.left (And.right (@Cash.Rules.max_rule ℝ qq11 qq14 0))
   have qq124 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq122 qq123
   have qq125 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ qq4 _ qq82 _ (@Cash.Proof.normAtom ℝ qq11 (u B)) qq79 (@Cash.Proof.ajs ℝ _ _ qq82)) (And.left qq89)
   have qq126 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq77) rfl
   have qq127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq80) (@Eq.refl Bool true)
   let qq128 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq77
   let qq129 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq80
   have qq130 := Cash.Proof.mulL _ _ _ _ _ _ qq126 qq127 (@Cash.Proof.aj ℝ qq11 qq128 qq129)
   let qq137 := Cash.Proof.pre qq6 1 Cash.Proof.eps
   have qq138 := @Cash.Proof.cLeaf ℝ qq11 qq137 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq139 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq6) qq138
   let qq140 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq137
   have qq141 := Cash.Proof.normSub _ _ _ _ _ qq99 qq139 (@Cash.Proof.aj ℝ qq11 qq114 qq140)
   have qq143 := fun (qq136 : max qq5 (v B) = qq5) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq141 qq136
   have qq146 := fun (qq144 : max qq5 (v B) = v B) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ qq6 _ qq140 _ (@Cash.Proof.normAtom ℝ _ _) qq139 (@Cash.Proof.aj ℝ _ _ qq140)) qq144
   have qq147 := And.right (@Cash.Rules.max_rule ℝ qq11 qq5 (v B))
   let qq149 := Cash.Proof.node qq114 qq140
   let qq151 := Cash.Proof.pre (v B) 1 Cash.Proof.eps
   have qq152 := @Cash.Proof.cLeaf ℝ qq11 qq151 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq153 := Cash.Proof.both _ _ _ _ _ _ _ qq152 qq117 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
   have qq154 := @Cash.Proof.cLeaf ℝ qq11 qq151 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq155 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq11 (v B)) qq154
   let qq156 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq151
   have qq157 := Cash.Proof.normSub _ _ _ _ _ qq99 qq155 (@Cash.Proof.ajs ℝ qq11 qq114 qq156)
   have qq158 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq33) (Cash.Proof.normNeg _ _ _ qq157 qq153) (@Cash.Proof.ajs ℝ _ qq35 _)
   have qq159 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq158 (And.left (@Cash.Rules.max_rule ℝ qq11 qq32 0))
   have qq160 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq4) qq139 (@Cash.Proof.ajs ℝ qq11 qq128 qq140)
   have qq161 := @Cash.Proof.cLeaf ℝ qq11 qq137 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq162 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq137
   have qq163 := @Cash.Proof.both ℝ _ qq140 qq128 qq162 qq82 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq161 qq78 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
   have qq164 := @Cash.Proof.aj ℝ qq11 qq162 (Cash.Proof.node qq82 qq65)
   have qq165 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq65 qq82) qq164
   have qq166 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq8) (Cash.Proof.normNeg _ _ _ qq160 qq163) qq165
   have qq167 := And.left (And.right (@Cash.Rules.max_rule ℝ qq11 0 qq7))
   have qq168 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq166 qq167
   let qq170 := max qq23 0
   have qq172 := fun (qq169 : qq170 = qq23) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ qq23 qq24 _ qq28 _ (@Cash.Proof.normSub ℝ _ qq3 _ qq81 qq156 _ qq76 qq155 (@Cash.Proof.ajs ℝ _ qq81 qq156)) qq27
     (@Cash.Proof.left0 ℝ _ qq156 qq81 qq28 _ _ (@Cash.Proof.ajs ℝ _ qq156 qq28) (@Cash.Proof.aj ℝ _ _ qq81))) qq169
   have qq174 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq11) qq27 (@Cash.Proof.azl ℝ qq11 qq28)
   have qq176 := fun (qq173 : qq170 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq174 qq173
   have qq177 := And.right (And.right (@Cash.Rules.max_rule ℝ qq11 qq23 0))
   have qq179 := Cash.Proof.right0 _ _ _ _ _ qq44 (@Cash.Proof.azl ℝ qq11 qq51)
   have qq180 := Cash.Proof.right1 _ _ _ _ _ qq179 (@Cash.Proof.aj ℝ qq11 qq53 qq51)
   have qq181 := @Cash.Proof.aj ℝ qq11 qq56 (Cash.Proof.node qq53 qq51)
   have qq183 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq8) qq91 (@Cash.Proof.azr ℝ qq11 qq65)
   have qq184 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq183 (And.left (@Cash.Rules.max_rule ℝ qq11 0 qq7))
   have qq185 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq13) qq91 (@Cash.Proof.azr ℝ qq11 qq20)
   have qq186 := And.left (And.right (@Cash.Rules.max_rule ℝ qq11 qq12 0))
   have qq187 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq185 qq186
   have qq188 := Cash.Proof.hadd _ _ _ _ _ qq184 qq187 (@Cash.Proof.ajs ℝ qq11 qq65 qq20)
   let qq196 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq151
   have qq197 := @Cash.Proof.left0 ℝ _ qq196 qq118 qq156 Cash.Proof.z qq118 qq154 (@Cash.Proof.azl ℝ qq11 qq118)
   let qq198 := Cash.Proof.node qq118 qq162
   have qq199 := @Cash.Proof.right0 ℝ _ qq156 qq162 (Cash.Proof.node qq196 qq118) qq118 qq198 qq197 (@Cash.Proof.aj ℝ qq11 qq118 qq162)
   have qq200 := Cash.Proof.right1 _ _ _ _ _ qq199 (@Cash.Proof.aj ℝ qq11 qq28 qq198)
   have qq201 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq35 qq65) (@Cash.Proof.aj ℝ qq11 qq20 qq66)
   have qq202 := Cash.Proof.both _ _ _ _ _ _ _ qq200 qq201 (@Cash.Proof.aj ℝ _ _ qq68)
   have qq204 := @Cash.Proof.right0 ℝ _ qq28 qq198 qq56 Cash.Proof.z qq198 qq26 (@Cash.Proof.azl ℝ qq11 qq198)
   have qq205 := @Cash.Proof.cLeaf ℝ qq11 qq19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq206 := @Cash.Proof.cLeaf ℝ qq11 qq34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq207 := Cash.Proof.both _ _ _ _ _ _ _ qq206 qq64 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
   have qq208 := @Cash.Proof.both ℝ _ qq53 qq54 qq20 qq66 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq205 qq207 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
   have qq209 := @Cash.Proof.both ℝ _ qq56 qq59 (Cash.Proof.node qq28 qq198) qq68 qq198 Cash.Proof.z qq198 qq204 qq208 (@Cash.Proof.azr ℝ qq11 qq198)
   have qq211 := Cash.Proof.both _ _ _ _ _ _ _ qq117 qq161 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
   have qq216 := Cash.Proof.left0 _ _ _ _ _ qq41 (@Cash.Proof.azl ℝ qq11 qq140)
   have qq217 := Cash.Proof.left1 _ _ _ _ _ qq216 (@Cash.Proof.aj ℝ qq11 qq196 qq140)
   let qq218 := Cash.Proof.node qq196 qq140
   have qq219 := Cash.Proof.right1 _ _ _ _ _ qq217 (@Cash.Proof.aj ℝ qq11 qq56 qq218)
   have qq220 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq56 qq218) qq59
   have qq222 := Cash.Proof.left1 _ _ _ _ _ qq64 (@Cash.Proof.azr ℝ qq11 qq52)
   have qq223 := Cash.Proof.both _ _ _ _ _ _ _ qq205 qq222 (@Cash.Proof.azl ℝ qq11 qq52)
   have qq224 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ qq56 qq218 qq28 _ _ _ _ qq26 (@Cash.Proof.both ℝ _ qq196 qq140 qq156 qq162 _ _ _ qq154 qq161 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z))
     (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)) qq223 (@Cash.Proof.azl ℝ qq11 qq52)
   let qq229 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq100
   have qq233 := @Cash.Proof.cLeaf ℝ qq11 qq80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq234 := @Cash.Proof.both ℝ _ qq156 qq81 qq196 qq129 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq152 qq233 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
   have qq235 := Cash.Proof.normSub _ _ _ _ _ qq76 qq155 (@Cash.Proof.ajs ℝ qq11 qq81 qq156)
   let qq236 := Cash.Proof.node qq56 qq196
   have qq237 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq56 qq196) (@Cash.Proof.aj ℝ qq11 qq236 qq129)
   have qq238 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq24) (Cash.Proof.normNeg _ _ _ qq235 qq234) qq237
   have qq239 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq238 (And.left (@Cash.Rules.max_rule ℝ qq11 qq23 0))
   have qq240 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq100) rfl
   have qq241 := Cash.Proof.mulL _ _ _ _ _ _ qq126 qq240 (@Cash.Proof.aj ℝ qq11 qq128 qq115)
   have qq243 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq83 (And.left (@Cash.Rules.min_rule ℝ qq11 qq3 (u B)))
   have qq244 := @Cash.Proof.cLeaf ℝ qq11 qq80 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq245 := @Cash.Proof.left1 ℝ _ qq115 qq129 qq81 Cash.Proof.z qq115 qq244 (@Cash.Proof.azr ℝ qq11 qq115)
   have qq246 := @Cash.Proof.both ℝ _ qq128 (Cash.Proof.node qq115 qq129) qq82 qq81 Cash.Proof.z qq115 qq115 qq78 qq245 (@Cash.Proof.azl ℝ qq11 qq115)
   have qq247 := Cash.Proof.left1 _ _ _ _ _ qq246 (@Cash.Proof.aj ℝ qq11 qq236 qq115)
   have qq249 := @Cash.Proof.right1 ℝ _ qq56 qq196 qq156 Cash.Proof.z qq56 qq152 (@Cash.Proof.azr ℝ qq11 qq56)
   have qq250 := @Cash.Proof.both ℝ _ qq156 qq229 qq236 qq115 qq56 Cash.Proof.z qq56 qq249 qq101 (@Cash.Proof.azr ℝ qq11 qq56)
   have qq251 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ qq229 qq156 _ (@Cash.Proof.normAtom ℝ qq11 (u B)) qq155 (@Cash.Proof.ajs ℝ _ qq229 qq156)) (vu B)
   have qq256 := @Cash.Proof.cLeaf ℝ qq11 qq100 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq257 := Cash.Proof.both _ _ _ _ _ _ _ qq256 qq233 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
   have qq258 := Cash.Proof.normSub _ _ _ _ _ qq76 qq102 (@Cash.Proof.ajs ℝ qq11 qq81 qq115)
   have qq259 := @Cash.Proof.aj ℝ qq11 qq229 (Cash.Proof.node qq20 qq129)
   have qq260 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq20 qq129) qq259
   have qq261 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq13) (Cash.Proof.normNeg _ _ _ qq258 qq257) qq260
   have qq262 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq261 (And.left (@Cash.Rules.max_rule ℝ qq11 qq12 0))
   let qq270 := Cash.Proof.node qq156 qq162
   have qq271 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq162 qq156) (@Cash.Proof.aj ℝ qq11 qq28 qq270)
   have qq272 := @Cash.Proof.cLeaf ℝ qq11 qq77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq273 := Cash.Proof.node qq65 qq81
   have qq274 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq65 qq81) (@Cash.Proof.aj ℝ qq11 qq115 qq273)
   let qq275 := Cash.Proof.node qq115 qq273
   have qq276 := Cash.Proof.both _ _ _ _ _ _ _ qq272 qq274 (@Cash.Proof.azl ℝ qq11 qq275)
   let qq277 := Cash.Proof.node qq28 qq270
   have qq278 := Cash.Proof.both _ _ _ _ _ _ _ qq271 qq276 (@Cash.Proof.aj ℝ qq11 qq277 qq275)
   let qq280 := Cash.Proof.node qq20 qq65
   have qq281 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq65 qq20) qq233 (@Cash.Proof.azr ℝ qq11 qq280)
   have qq282 := Cash.Proof.both _ _ _ _ _ _ _ qq256 qq281 (@Cash.Proof.azl ℝ qq11 qq280)
   have qq283 := Cash.Proof.left1 _ _ _ _ _ qq282 (@Cash.Proof.aj ℝ qq11 qq277 qq280)
   let qq290 := Cash.Proof.node qq57 qq140
   have qq291 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq140 qq57) (@Cash.Proof.aj ℝ qq11 qq196 qq290)
   let qq292 := Cash.Proof.node qq196 qq290
   have qq293 := Cash.Proof.right1 _ _ _ _ _ qq291 (@Cash.Proof.aj ℝ qq11 qq56 qq292)
   have qq294 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq56 qq292) qq59
   have qq296 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.right1 ℝ _ qq56 qq292 qq21 qq218 _ (@Cash.Proof.right1 ℝ _ qq196 qq290 qq21 qq140 qq218 (@Cash.Proof.right0 ℝ _ qq57 qq140 qq21 _ qq140 qq41 (@Cash.Proof.azl ℝ qq11 qq140))
     (@Cash.Proof.aj ℝ qq11 qq196 qq140)) (@Cash.Proof.aj ℝ qq11 qq56 qq218)) qq220
   have qq302 := fun (qq72 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node qq58 qq59)) => have qq227 := (fun (qq90 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node qq82 qq81)) => have qq131 := (Cash.Proof.hadd _ _ _ _ _ qq125
     (Cash.Proof.heqMul _ _ _ qq90 qq130) (@Cash.Proof.both ℝ _ qq82 _ qq128 qq129 _ _ _ (@Cash.Proof.cLeaf ℝ _ qq77 _ _ (@Eq.refl Bool true)) (@Cash.Proof.aj ℝ _ _ qq129) (@Cash.Proof.azl ℝ _ _)) :);
     have qq132 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq124 qq131 (@Cash.Proof.aj ℝ _ qq57 _) :); have qq133 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq121 qq132 (@Cash.Proof.both ℝ _ qq118 qq81 qq57 _ _ _ _
     (@Cash.Proof.aj ℝ _ qq118 qq57) (@Cash.Proof.right1 ℝ _ _ qq129 qq81 _ _ (@Cash.Proof.cLeaf ℝ _ qq80 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have qq135 := (fun
     (qq112 : Cash.Proof.Holds Cash.Proof.Kind.eq qq116) => have qq134 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq112 qq133 (@Cash.Proof.both ℝ _ _ qq115 _ _ _ _ _ (@Cash.Proof.both ℝ _ qq114 qq21 qq118 qq57 _ _ _ qq117 qq41
     (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ qq100 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)) :); (Cash.Proof.hfalse qq134 :) :); have qq150 := (Cash.Proof.hadd _ _ _ _ _ (Or.resolve_left
     (Or.imp qq106 qq110 qq111) qq135) qq72 (@Cash.Proof.right0 ℝ _ qq58 qq59 qq21 qq56 _ (@Cash.Proof.right1 ℝ _ qq56 qq57 qq21 _ qq56 qq41 (@Cash.Proof.azr ℝ _ qq56)) (@Cash.Proof.aj ℝ _ qq56 qq59)) :);
     have qq182 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq94 qq150 (Cash.Proof.right1 _ _ _ _ _ qq180 qq181) :); have qq189 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq182 qq188
     (@Cash.Proof.left1 ℝ _ qq56 _ _ _ qq56 (@Cash.Proof.both ℝ _ qq53 qq51 qq20 qq65 _ _ _ (@Cash.Proof.cLeaf ℝ _ qq19 _ _ (@Eq.refl Bool true)) qq64 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ qq56)) :); have qq191 := (fun
     (qq178 : Cash.Proof.Holds Cash.Proof.Kind.eq qq28) => have qq190 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq178 qq189 qq40 :); (Cash.Proof.hfalse qq190 :) :); have qq192 := (Or.resolve_right (Or.imp qq172 qq176 qq177) qq191 :);
     have qq193 := (Cash.Proof.hadd _ _ _ _ _ qq192 (Cash.Proof.heqMul _ _ _ qq90 qq130) (@Cash.Proof.left1 ℝ _ _ qq81 _ qq128 _ (@Cash.Proof.right1 ℝ _ qq128 qq129 qq81 _ qq128 (@Cash.Proof.cLeaf ℝ _ qq80 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azr ℝ _ qq128)) (@Cash.Proof.aj ℝ _ _ qq128)) :); have qq194 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq168 qq193 (@Cash.Proof.both ℝ _ qq162 _ _ qq128 _ qq65 _ (@Cash.Proof.right1 ℝ _ qq28 qq156 qq162 _ _
     (@Cash.Proof.ajs ℝ _ qq162 qq156) (@Cash.Proof.aj ℝ _ qq28 _)) (@Cash.Proof.left0 ℝ _ qq82 qq65 qq128 _ qq65 (@Cash.Proof.cLeaf ℝ _ qq77 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ qq65)) (@Cash.Proof.aj ℝ _ _ qq65)) :);
     have qq195 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq194 qq187 (@Cash.Proof.left1 ℝ _ _ qq65 qq20 _ _ (@Cash.Proof.ajs ℝ qq11 qq65 qq20) (@Cash.Proof.aj ℝ _ _ _)) :);
     have qq203 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq159 qq195 qq202 :); have qq210 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq150 qq203 qq209 :); have qq213 := (fun
     (qq148 : Cash.Proof.Holds Cash.Proof.Kind.eq qq149) => have qq212 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq148 qq210 qq211 :); (Cash.Proof.hfalse qq212 :) :); have qq214 := (Or.resolve_left (Or.imp qq143 qq146
     (And.right qq147)) qq213 :); have qq215 := (Cash.Proof.hadd _ _ _ _ _ (Or.resolve_left (Or.imp qq106 qq110 qq111) qq135) qq214 (@Cash.Proof.right1 ℝ _ qq196 qq140 qq21 _ _ (@Cash.Proof.aj ℝ _ qq21 qq140)
     (@Cash.Proof.aj ℝ _ qq196 _)) :); have qq221 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq215 qq72 (Cash.Proof.right0 _ _ _ _ _ qq219 qq220) :);
     have qq225 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq221 qq195 qq224 :); have qq226 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq94 qq225 qq44 :); (Cash.Proof.hfalse qq226 :) :);
     have qq231 := (Cash.Proof.hadd _ _ _ _ _ qq184 qq72 (@Cash.Proof.right1 ℝ _ qq58 qq59 qq65 _ _ (@Cash.Proof.right1 ℝ _ qq53 qq54 qq65 qq52 _ (@Cash.Proof.right1 ℝ _ qq52 qq51 qq65 _ qq52 qq49 (@Cash.Proof.azr ℝ qq11 qq52))
     (@Cash.Proof.aj ℝ _ qq53 qq52)) (@Cash.Proof.aj ℝ _ qq58 _)) :); have qq300 := (fun (qq228 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node qq82 qq229)) => have qq242 := (Cash.Proof.hadd _ _ _ _ _ qq239
     (Cash.Proof.heqMul _ _ _ qq228 qq241) (@Cash.Proof.left1 ℝ _ qq236 qq129 _ _ _ (@Cash.Proof.right1 ℝ _ qq128 qq115 qq129 _ _ (@Cash.Proof.ajs ℝ _ qq129 qq115) (@Cash.Proof.aj ℝ _ qq128 _)) (@Cash.Proof.aj ℝ _ qq236 _)) :);
     have qq248 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq242 qq243 qq247 :); have qq252 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq251 qq248 qq250 :); have qq254 := (fun (qq232 : Cash.Proof.Holds Cash.Proof.Kind.eq qq28) =>
     have qq253 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq232 qq252 qq40 :); (Cash.Proof.hfalse qq253 :) :); have qq255 := (Or.resolve_right (Or.imp qq172 qq176 qq177) qq254 :); have qq263 := (Cash.Proof.hadd _ _ _ _ _ qq255 qq262
     (@Cash.Proof.left1 ℝ _ _ qq81 _ _ _ (@Cash.Proof.right1 ℝ _ qq229 _ qq81 qq20 _ (@Cash.Proof.right1 ℝ _ qq20 qq129 qq81 _ qq20 qq233 (@Cash.Proof.azr ℝ qq11 qq20)) (@Cash.Proof.aj ℝ _ qq229 qq20)) (@Cash.Proof.aj ℝ _ _ _)) :);
     have qq264 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq159 qq263 (@Cash.Proof.both ℝ _ _ qq35 _ _ _ _ _ (@Cash.Proof.right1 ℝ _ qq28 qq156 _ qq118 _ qq197 (@Cash.Proof.aj ℝ _ qq28 qq118))
     (@Cash.Proof.right1 ℝ _ qq229 qq20 qq35 _ _ (@Cash.Proof.ajs ℝ _ qq35 qq20) (@Cash.Proof.aj ℝ _ qq229 _)) (@Cash.Proof.aj ℝ _ _ _)) :); have qq265 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq231 qq264
     (@Cash.Proof.both ℝ _ qq58 _ _ _ _ qq229 _ (@Cash.Proof.both ℝ _ qq56 qq57 qq28 qq118 _ _ _ qq26 (@Cash.Proof.ajs ℝ _ qq57 qq118) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.right1 ℝ _ qq229 _ _ _ qq229
     (@Cash.Proof.both ℝ _ qq53 qq52 qq20 qq35 _ _ _ qq205 qq206 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ qq229)) (@Cash.Proof.aj ℝ _ _ qq229)) :); have qq267 := (fun (qq230 : Cash.Proof.Holds Cash.Proof.Kind.eq qq116) =>
     have qq266 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq230 qq265 (@Cash.Proof.both ℝ _ _ qq115 _ qq229 _ _ _ (@Cash.Proof.both ℝ _ qq114 qq21 qq118 qq57 _ _ _ qq117 qq41 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)) qq256
     (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)) :); (Cash.Proof.hfalse qq266 :) :); have qq269 := (Cash.Proof.hadd _ _ _ _ _ qq255 (Cash.Proof.heqMul _ _ _ qq228 qq241) (@Cash.Proof.left1 ℝ _ _ qq81 _ _ _
     (@Cash.Proof.right1 ℝ _ qq128 qq115 qq81 _ _ (@Cash.Proof.ajs ℝ qq11 qq81 qq115) (@Cash.Proof.aj ℝ _ qq128 _)) (@Cash.Proof.aj ℝ _ _ _)) :); have qq279 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq168 qq269 qq278 :);
     have qq284 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq279 qq262 qq283 :); have qq285 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq159 qq284 qq202 :); have qq286 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _
     (@Cash.Proof.hadd ℝ _ _ _ qq21 _ _ (Or.resolve_left (Or.imp qq106 qq110 qq111) qq267) qq72 (@Cash.Proof.right0 ℝ _ qq58 qq59 qq21 qq56 _ (@Cash.Proof.right1 ℝ _ qq56 qq57 qq21 _ qq56 qq41 (@Cash.Proof.azr ℝ qq11 qq56))
     (@Cash.Proof.aj ℝ _ qq56 qq59))) qq285 qq209 :); have qq288 := (fun (qq268 : Cash.Proof.Holds Cash.Proof.Kind.eq qq149) => have qq287 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq268 qq286 qq211 :); (Cash.Proof.hfalse qq287 :) :);
     have qq289 := (Or.resolve_left (Or.imp qq143 qq146 (And.right qq147)) qq288 :); have qq295 := (Cash.Proof.hadd _ _ _ _ _ qq289 qq72 (Cash.Proof.right0 _ _ _ _ _ qq293 qq294) :); have qq297 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
     (Or.resolve_left (Or.imp qq106 qq110 qq111) qq267) qq295 qq296 :); have qq298 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq297 qq284 qq224 :);
     have qq299 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq94 qq298 qq44 :); (Cash.Proof.hfalse qq299 :) :); (Or.elim (Or.imp qq85 qq88 (And.right qq89)) qq227 qq300 :)
   let qq305 := max qq12 0
   have qq307 := fun (qq304 : qq305 = qq12) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ qq12 qq13 _ qq53 _ qq258 (@Cash.Proof.normNeg ℝ _ qq13 qq20 qq53 (@Cash.Proof.normAtom ℝ qq11 qq13) qq43)
     (@Cash.Proof.left1 ℝ _ qq115 qq81 qq53 _ _ (@Cash.Proof.ajs ℝ _ qq81 qq53) (@Cash.Proof.aj ℝ _ qq115 _))) qq304
   have qq309 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq13) qq43
   have qq310 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq11) qq309 (@Cash.Proof.azl ℝ qq11 qq53)
   have qq312 := fun (qq308 : qq305 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq310 qq308
   have qq313 := And.right (And.right (@Cash.Rules.max_rule ℝ qq11 qq12 0))
   let qq315 := Cash.Proof.node qq53 qq81
   let qq317 := max 0 qq7
   have qq318 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq11) qq50 (@Cash.Proof.azl ℝ qq11 qq51)
   have qq320 := fun (qq316 : qq317 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq318 qq316
   have qq323 := fun (qq321 : qq317 = qq7) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ qq7 qq8 _ qq51 _ qq160 qq50 (@Cash.Proof.left1 ℝ _ qq140 qq128 qq51 _ _ (@Cash.Proof.aj ℝ _ qq128 qq51)
     (@Cash.Proof.aj ℝ _ qq140 _))) qq321
   have qq324 := And.right (And.right (@Cash.Rules.max_rule ℝ qq11 0 qq7))
   let qq327 := max qq32 0
   have qq329 := fun (qq326 : qq327 = qq32) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ qq32 qq33 _ qq52 _ qq157 (@Cash.Proof.normNeg ℝ _ qq33 qq35 qq52 (@Cash.Proof.normAtom ℝ qq11 qq33) qq44)
     (@Cash.Proof.aj ℝ _ _ qq52)) qq326
   have qq331 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq33) qq44
   have qq332 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq11) qq331 (@Cash.Proof.azl ℝ qq11 qq52)
   have qq334 := fun (qq330 : qq327 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq332 qq330
   have qq335 := And.right (And.right (@Cash.Rules.max_rule ℝ qq11 qq32 0))
   let qq337 := Cash.Proof.node (Cash.Proof.node qq156 qq114) qq52
   have qq338 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq15 qq14 qq57 _ _ (@Cash.Proof.normAtom ℝ qq11 qq15) (@Cash.Proof.normNeg ℝ _ qq14 _ _ qq103
     (@Cash.Proof.both ℝ _ qq114 qq115 qq118 qq229 _ _ _ qq117 qq256 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z))) (@Cash.Proof.right0 ℝ _ qq118 qq229 qq57 _ _ (@Cash.Proof.ajs ℝ _ qq57 qq118) (@Cash.Proof.aj ℝ _ _ qq229))) (And.left
     (@Cash.Rules.max_rule ℝ qq11 qq14 0))
   have qq340 := @Cash.Proof.right1 ℝ _ qq118 qq57 qq21 Cash.Proof.z qq118 qq41 (@Cash.Proof.azr ℝ qq11 qq118)
   let qq341 := Cash.Proof.node qq28 qq118
   have qq342 := @Cash.Proof.left1 ℝ _ qq28 qq21 (Cash.Proof.node qq118 qq57) qq118 qq341 qq340 (@Cash.Proof.aj ℝ qq11 qq28 qq118)
   have qq343 := @Cash.Proof.left0 ℝ _ qq20 qq66 qq53 Cash.Proof.z qq66 qq43 (@Cash.Proof.azl ℝ qq11 qq66)
   have qq344 := @Cash.Proof.right0 ℝ _ qq53 qq81 qq68 qq66 (Cash.Proof.node qq66 qq81) qq343 (@Cash.Proof.aj ℝ qq11 qq66 qq81)
   have qq345 := @Cash.Proof.aj ℝ qq11 qq341 (Cash.Proof.node qq66 qq81)
   have qq352 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.right1 ℝ _ qq115 _ qq51 _ _ (@Cash.Proof.right0 ℝ _ qq66 qq81 qq51 qq35 _ (@Cash.Proof.right1 ℝ _ qq35 qq65 qq51 _ qq35 qq64 (@Cash.Proof.azr ℝ qq11 qq35))
     (@Cash.Proof.aj ℝ _ qq35 qq81)) (@Cash.Proof.aj ℝ _ qq115 _)) (@Cash.Proof.aj ℝ _ qq28 _)
   let qq358 := Cash.Proof.node qq140 (Cash.Proof.node qq128 qq51)
   have qq360 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq6) qq119 (@Cash.Proof.ajs ℝ qq11 qq162 qq118)
   have qq361 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq360 (And.left (@Cash.Rules.max_rule ℝ qq11 qq5 (v B)))
   have qq363 := @Cash.Proof.right0 ℝ _ qq115 qq315 qq229 Cash.Proof.z qq315 qq101 (@Cash.Proof.azl ℝ qq11 qq315)
   have qq364 := @Cash.Proof.left1 ℝ _ qq82 qq229 (Cash.Proof.node qq115 qq315) qq315 (Cash.Proof.node qq82 qq315) qq363 (@Cash.Proof.aj ℝ qq11 qq82 qq315)
   have qq365 := @Cash.Proof.aj ℝ qq11 qq198 (Cash.Proof.node qq82 qq315)
   have qq368 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.right1 ℝ _ qq118 _ qq21 qq162 qq198 (@Cash.Proof.right0 ℝ _ qq57 qq162 qq21 _ qq162 qq41 (@Cash.Proof.azl ℝ _ qq162)) (@Cash.Proof.aj ℝ qq11 qq118 qq162))
     (@Cash.Proof.aj ℝ qq11 qq28 qq198)
   have qq369 := Cash.Proof.both _ _ _ _ _ _ _ qq368 (@Cash.Proof.right1 ℝ _ qq82 qq315 qq68 _ _ qq344 (@Cash.Proof.aj ℝ _ qq82 _)) (@Cash.Proof.aj ℝ _ _ _)
   have qq371 := Cash.Proof.right1 _ _ _ _ _ qq161 (@Cash.Proof.azr ℝ qq11 qq118)
   have qq372 := Cash.Proof.right1 _ _ _ _ _ qq371 (@Cash.Proof.aj ℝ qq11 qq28 qq118)
   have qq373 := Cash.Proof.both _ _ _ _ _ _ _ qq372 (@Cash.Proof.both ℝ _ qq128 qq51 qq82 _ _ _ _ qq78 (@Cash.Proof.right0 ℝ _ qq66 qq81 qq51 qq35 _ (@Cash.Proof.right1 ℝ _ qq35 qq65 qq51 _ qq35 qq64 (@Cash.Proof.azr ℝ qq11 qq35))
     (@Cash.Proof.aj ℝ _ qq35 qq81)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ qq341 _)
   have qq378 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq6) qq155 (@Cash.Proof.ajs ℝ qq11 qq162 qq156)
   have qq379 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq378 (And.left qq147)
   have qq381 := @Cash.Proof.right0 ℝ _ qq156 qq162 qq196 Cash.Proof.z qq162 qq154 (@Cash.Proof.azl ℝ qq11 qq162)
   have qq382 := @Cash.Proof.left1 ℝ _ qq56 qq196 qq270 qq162 (Cash.Proof.node qq56 qq162) qq381 (@Cash.Proof.aj ℝ qq11 qq56 qq162)
   have qq383 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq56 qq162) (Cash.Proof.node qq52 qq129)
   have qq384 := Cash.Proof.both _ _ _ _ _ _ _ qq382 (@Cash.Proof.ajs ℝ qq11 qq129 qq52) qq383
   have qq387 := @Cash.Proof.right1 ℝ _ qq35 qq65 qq51 Cash.Proof.z qq35 qq64 (@Cash.Proof.azr ℝ qq11 qq35)
   let qq388 := Cash.Proof.node qq35 qq81
   have qq389 := @Cash.Proof.right0 ℝ _ qq66 qq81 qq51 qq35 qq388 qq387 (@Cash.Proof.aj ℝ qq11 qq35 qq81)
   have qq390 := Cash.Proof.right1 _ _ _ _ _ qq389 (@Cash.Proof.aj ℝ qq11 qq115 qq388)
   let qq391 := Cash.Proof.node qq115 qq388
   have qq392 := Cash.Proof.left1 _ _ _ _ _ qq390 (@Cash.Proof.aj ℝ qq11 qq128 qq391)
   let qq393 := Cash.Proof.node qq28 qq140
   have qq394 := @Cash.Proof.aj ℝ qq11 qq393 (Cash.Proof.node qq128 qq391)
   have qq395 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq140 qq28) qq392 qq394
   have qq397 := Cash.Proof.both _ _ _ _ _ _ _ qq26 qq138 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
   have qq398 := Cash.Proof.both _ _ _ _ _ _ _ qq206 qq244 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
   have qq399 := Cash.Proof.right1 _ _ _ _ _ qq398 (@Cash.Proof.azr ℝ qq11 qq115)
   have qq400 := Cash.Proof.right1 _ _ _ _ _ qq399 (@Cash.Proof.aj ℝ qq11 qq128 qq115)
   have qq401 := @Cash.Proof.azl ℝ qq11 (Cash.Proof.node qq128 qq115)
   have qq403 := Cash.Proof.both _ _ _ _ _ _ _ qq272 qq101 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
   have qq409 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq24) qq91 (@Cash.Proof.azr ℝ qq11 qq56)
   have qq410 := And.left (And.right (@Cash.Rules.max_rule ℝ qq11 qq23 0))
   have qq411 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq409 qq410
   have qq413 := Cash.Proof.hadd _ _ _ _ _ qq239 qq121 (@Cash.Proof.both ℝ _ qq236 qq129 qq118 qq81 _ _ _ (@Cash.Proof.left1 ℝ _ qq56 qq196 qq118 _ _ (@Cash.Proof.aj ℝ _ qq196 qq118) (@Cash.Proof.aj ℝ _ qq56 _)) qq244
     (@Cash.Proof.azr ℝ _ _))
   have qq418 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq52 qq51) (@Cash.Proof.aj ℝ qq11 qq53 qq54)
   have qq421 := Cash.Proof.left1 _ _ _ _ _ qq41 (@Cash.Proof.azr ℝ qq11 qq28)
   have qq422 := Cash.Proof.both _ _ _ _ _ _ _ qq44 qq49 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
   have qq423 := Cash.Proof.both _ _ _ _ _ _ _ qq43 qq422 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
   have qq424 := Cash.Proof.both _ _ _ _ _ _ _ qq421 qq423 (@Cash.Proof.azr ℝ qq11 qq28)
   have qq432 := Cash.Proof.right0 _ _ _ _ _ qq41 (@Cash.Proof.azl ℝ qq11 qq140)
   have qq433 := Cash.Proof.left1 _ _ _ _ _ qq432 (@Cash.Proof.aj ℝ qq11 qq28 qq140)
   have qq434 := Cash.Proof.left1 _ _ _ _ _ qq49 (@Cash.Proof.azr ℝ qq11 qq35)
   have qq435 := Cash.Proof.both _ _ _ _ _ _ _ qq43 qq434 (@Cash.Proof.azl ℝ qq11 qq35)
   have qq436 := @Cash.Proof.right1 ℝ _ qq128 (Cash.Proof.node qq53 qq51) qq68 qq35 (Cash.Proof.node qq128 qq35) qq435 (@Cash.Proof.aj ℝ qq11 qq128 qq35)
   have qq437 := @Cash.Proof.aj ℝ qq11 qq393 (Cash.Proof.node qq128 qq35)
   have qq448 := Cash.Proof.both _ _ _ _ _ _ _ qq152 qq138 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
   have qq452 := fun (qq303 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node qq29 qq68)) => have qq406 := (fun (qq314 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node qq115 qq315)) =>
     have qq339 := (Cash.Proof.hadd _ _ _ _ _ qq338 qq314 (@Cash.Proof.left1 ℝ _ _ qq229 _ qq315 _ (@Cash.Proof.right0 ℝ _ qq115 qq315 qq229 _ qq315 qq101 (@Cash.Proof.azl ℝ _ qq315)) (@Cash.Proof.aj ℝ _ _ qq315)) :);
     have qq346 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq303 qq339 (Cash.Proof.both _ _ _ _ _ _ _ qq342 qq344 qq345) :); have qq351 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq303 (@Cash.Proof.hadd ℝ _ _ _ qq57 _ _ qq124 qq314
     (@Cash.Proof.aj ℝ _ qq57 _)) (@Cash.Proof.both ℝ _ qq29 qq68 qq57 _ qq28 _ _ (@Cash.Proof.left1 ℝ _ qq28 qq21 qq57 _ qq28 qq41 (@Cash.Proof.azr ℝ _ qq28)) (@Cash.Proof.right1 ℝ _ qq115 qq315 qq68 _ _ qq344 (@Cash.Proof.aj ℝ _ qq115 _))
     (@Cash.Proof.aj ℝ _ qq28 _)) :); have qq356 := (fun (qq325 : Cash.Proof.Holds Cash.Proof.Kind.eq qq51) => have qq347 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq325 qq346 (@Cash.Proof.right1 ℝ _ qq341 _ qq51 _ _
     (@Cash.Proof.right0 ℝ _ qq66 qq81 qq51 qq35 _ (@Cash.Proof.right1 ℝ _ qq35 qq65 qq51 _ qq35 qq64 (@Cash.Proof.azr ℝ qq11 qq35)) (@Cash.Proof.aj ℝ _ qq35 qq81)) (@Cash.Proof.aj ℝ _ qq341 _)) :);
     have qq348 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq239 qq347 (@Cash.Proof.both ℝ _ qq236 qq129 qq341 _ _ qq35 _ (@Cash.Proof.both ℝ _ qq56 qq196 qq28 qq118 _ _ _ qq26 (@Cash.Proof.aj ℝ _ qq196 qq118) (@Cash.Proof.azl ℝ _ _))
     (@Cash.Proof.right1 ℝ _ qq35 qq81 qq129 _ qq35 qq244 (@Cash.Proof.azr ℝ qq11 qq35)) (@Cash.Proof.aj ℝ _ _ qq35)) :); have qq350 := (fun (qq336 : Cash.Proof.Holds Cash.Proof.Kind.eq qq337) =>
     have qq349 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq336 qq348 (@Cash.Proof.both ℝ _ _ qq52 _ qq35 _ _ _ qq153 qq206 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)) :); (Cash.Proof.hfalse qq349 :) :);
     have qq353 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq325 qq351 qq352 :); have qq354 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hadd ℝ _ _ _ _ _ _ qq239 qq251
     (@Cash.Proof.both ℝ _ qq236 qq129 qq156 qq229 qq56 _ _ (@Cash.Proof.left1 ℝ _ qq56 qq196 qq156 _ qq56 qq154 (@Cash.Proof.azr ℝ qq11 qq56)) (@Cash.Proof.ajs ℝ _ qq129 qq229) (@Cash.Proof.aj ℝ _ qq56 _))) qq353
     (@Cash.Proof.both ℝ _ qq56 _ qq28 _ _ qq35 qq35 qq26 (@Cash.Proof.both ℝ _ qq229 qq129 qq115 _ _ qq35 qq35 qq101 (@Cash.Proof.right1 ℝ _ qq35 qq81 qq129 _ qq35 qq244 (@Cash.Proof.azr ℝ qq11 qq35)) (@Cash.Proof.azl ℝ _ qq35))
     (@Cash.Proof.azl ℝ _ qq35)) :); have qq355 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Or.resolve_left (Or.imp qq329 qq334 qq335) qq350) qq354 qq206 :); (Cash.Proof.hfalse qq355 :) :);
     have qq362 := (Cash.Proof.hadd _ _ _ _ _ qq361 qq314 (@Cash.Proof.aj ℝ _ qq198 _) :); have qq366 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq125 qq362 (Cash.Proof.right1 _ _ _ _ _ qq364 qq365) :);
     have qq367 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq366 qq124 (@Cash.Proof.left0 ℝ _ qq198 _ qq57 _ _ (@Cash.Proof.left1 ℝ _ qq118 qq162 qq57 _ _ (@Cash.Proof.ajs ℝ _ qq162 qq57) (@Cash.Proof.aj ℝ _ qq118 _))
     (@Cash.Proof.aj ℝ _ _ _)) :); have qq370 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq303 qq367 qq369 :); have qq386 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq303 (@Cash.Proof.hadd ℝ _ _ _ _ qq57 _ qq314 qq124
     (@Cash.Proof.ajs ℝ _ _ qq57)) (@Cash.Proof.both ℝ _ qq29 qq68 qq57 _ qq28 _ _ (@Cash.Proof.left1 ℝ _ qq28 qq21 qq57 _ qq28 qq41 (@Cash.Proof.azr ℝ _ qq28)) (@Cash.Proof.right1 ℝ _ qq115 qq315 qq68 _ _ qq344
     (@Cash.Proof.aj ℝ _ qq115 _)) (@Cash.Proof.aj ℝ _ qq28 _)) :); have qq405 := (fun (qq357 : Cash.Proof.Holds Cash.Proof.Kind.eq qq358) => have qq374 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq357 qq370 qq373 :);
     have qq375 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq239 qq374 (@Cash.Proof.both ℝ _ qq236 qq129 qq341 _ _ qq35 _ (@Cash.Proof.both ℝ _ qq56 qq196 qq28 qq118 _ _ _ qq26 (@Cash.Proof.aj ℝ _ qq196 qq118) (@Cash.Proof.azl ℝ _ _))
     (@Cash.Proof.right1 ℝ _ qq35 qq81 qq129 _ qq35 qq244 (@Cash.Proof.azr ℝ qq11 qq35)) (@Cash.Proof.aj ℝ _ _ qq35)) :); have qq377 := (fun (qq359 : Cash.Proof.Holds Cash.Proof.Kind.eq qq337) =>
     have qq376 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq359 qq375 (@Cash.Proof.both ℝ _ _ qq52 _ qq35 _ _ _ qq153 qq206 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)) :); (Cash.Proof.hfalse qq376 :) :);
     have qq380 := (Cash.Proof.hadd _ _ _ _ _ (Or.resolve_left (Or.imp qq329 qq334 qq335) qq377) qq379 (@Cash.Proof.ajs ℝ qq11 qq52 qq270) :); have qq385 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq239 qq380 qq384 :);
     have qq396 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq357 qq386 qq395 :); have qq402 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq385 qq396 (Cash.Proof.both _ _ _ _ _ _ _ qq397 qq400 qq401) :);
     have qq404 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq125 qq402 qq403 :); (Cash.Proof.hfalse qq404 :) :); (Or.elim (Or.imp qq320 qq323 qq324) qq356 qq405 :) :); have qq451 := (fun
     (qq407 : Cash.Proof.Holds Cash.Proof.Kind.eq qq53) => have qq427 := (fun (qq408 : Cash.Proof.Holds Cash.Proof.Kind.eq qq51) => have qq414 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq303 (@Cash.Proof.hadd ℝ _ _ _ _ qq57 _
     (@Cash.Proof.hadd ℝ _ _ _ qq51 qq53 _ qq408 qq407 (@Cash.Proof.ajs ℝ _ qq51 qq53)) qq124 (@Cash.Proof.ajs ℝ _ _ qq57)) (@Cash.Proof.both ℝ _ qq29 qq68 qq57 _ qq28 qq35 _ (@Cash.Proof.left1 ℝ _ qq28 qq21 qq57 _ qq28 qq41
     (@Cash.Proof.azr ℝ _ qq28)) (@Cash.Proof.both ℝ _ qq20 qq66 qq53 qq51 _ qq35 qq35 qq43 (@Cash.Proof.left1 ℝ _ qq35 qq65 qq51 _ qq35 qq49 (@Cash.Proof.azr ℝ qq11 qq35)) (@Cash.Proof.azl ℝ _ qq35)) (@Cash.Proof.aj ℝ _ qq28 qq35)) :);
     have qq415 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq413 qq414 (@Cash.Proof.right0 ℝ _ qq28 qq35 _ _ _ (@Cash.Proof.left0 ℝ _ qq56 _ qq28 _ _ qq26 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ qq35)) :);
     have qq417 := (fun (qq412 : Cash.Proof.Holds Cash.Proof.Kind.eq qq337) => have qq416 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq412 qq415 (@Cash.Proof.both ℝ _ _ qq52 _ qq35 _ _ _ qq153 qq206
     (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)) :); (Cash.Proof.hfalse qq416 :) :); have qq419 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Or.resolve_left (Or.imp qq329 qq334 qq335) qq417) (@Cash.Proof.hadd ℝ _ _ _ qq51 qq53 _ qq408 qq407
     (@Cash.Proof.ajs ℝ _ qq51 qq53)) qq418 :); have qq420 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq419 qq124 (@Cash.Proof.ajs ℝ qq11 qq59 qq57) :); have qq425 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq303 qq420 qq424 :);
     have qq426 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq411 qq425 qq26 :); (Cash.Proof.hfalse qq426 :) :); have qq450 := (fun (qq428 : Cash.Proof.Holds Cash.Proof.Kind.eq qq358) =>
     have qq430 := (Cash.Proof.hadd _ _ _ _ _ qq428 qq407 (@Cash.Proof.left1 ℝ _ qq140 _ qq53 _ _ (@Cash.Proof.left1 ℝ _ qq128 qq51 qq53 _ _ (@Cash.Proof.ajs ℝ _ qq51 qq53) (@Cash.Proof.aj ℝ _ qq128 _)) (@Cash.Proof.aj ℝ _ qq140 _)) :);
     have qq431 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq430 qq124 (@Cash.Proof.left0 ℝ _ qq140 _ qq57 qq290 _ (@Cash.Proof.ajs ℝ qq11 qq140 qq57) (@Cash.Proof.aj ℝ _ qq290 _)) :);
     have qq438 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq303 qq431 (Cash.Proof.both _ _ _ _ _ _ _ qq433 qq436 qq437) :); have qq439 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq239 qq438
     (@Cash.Proof.both ℝ _ qq236 qq129 qq393 _ qq218 _ _ (@Cash.Proof.both ℝ _ qq56 qq196 qq28 qq140 _ qq218 qq218 qq26 (@Cash.Proof.aj ℝ qq11 qq196 qq140) (@Cash.Proof.azl ℝ _ qq218)) (@Cash.Proof.right1 ℝ _ qq128 qq35 qq129 _ _
     (@Cash.Proof.ajs ℝ _ qq129 qq35) (@Cash.Proof.aj ℝ _ qq128 _)) (@Cash.Proof.aj ℝ _ qq218 _)) :); have qq440 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hadd ℝ _ _ _ qq198 _ _ qq361 qq243
     (@Cash.Proof.aj ℝ _ qq198 _)) qq439 (@Cash.Proof.both ℝ _ qq198 _ qq218 _ _ qq35 _ (@Cash.Proof.both ℝ _ qq118 qq162 qq196 qq140 _ _ _ (@Cash.Proof.ajs ℝ _ qq118 qq196) qq138 (@Cash.Proof.azr ℝ _ _))
     (@Cash.Proof.both ℝ _ qq82 qq81 qq128 _ _ qq35 qq35 qq272 (@Cash.Proof.right1 ℝ _ qq35 qq129 qq81 _ qq35 qq233 (@Cash.Proof.azr ℝ qq11 qq35)) (@Cash.Proof.azl ℝ qq11 qq35)) (@Cash.Proof.aj ℝ _ _ qq35)) :); have qq442 := (fun
     (qq429 : Cash.Proof.Holds Cash.Proof.Kind.eq qq337) => have qq441 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq429 qq440 (@Cash.Proof.both ℝ _ _ qq52 _ qq35 _ _ _ qq153 qq206 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)) :);
     (Cash.Proof.hfalse qq441 :) :); have qq443 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Or.resolve_left (Or.imp qq329 qq334 qq335) qq442) qq430 (@Cash.Proof.right1 ℝ _ qq140 _ qq52 _ _
     (@Cash.Proof.right1 ℝ _ qq128 _ qq52 qq59 _ qq418 (@Cash.Proof.aj ℝ _ qq128 qq59)) (@Cash.Proof.aj ℝ _ qq140 _)) :); have qq444 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq443 qq124 (@Cash.Proof.left0 ℝ _ qq140 _ qq57 qq290 _
     (@Cash.Proof.ajs ℝ qq11 qq140 qq57) (@Cash.Proof.aj ℝ _ qq290 _)) :); have qq445 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq303 qq444 (@Cash.Proof.both ℝ _ qq29 qq68 qq290 _ qq393 qq128 _ qq433
     (@Cash.Proof.right1 ℝ _ qq128 qq59 qq68 _ qq128 qq423 (@Cash.Proof.azr ℝ _ qq128)) (@Cash.Proof.aj ℝ _ qq393 qq128)) :); have qq446 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq239 qq445
     (@Cash.Proof.both ℝ _ qq236 qq129 qq393 qq128 qq218 _ _ (@Cash.Proof.both ℝ _ qq56 qq196 qq28 qq140 _ qq218 qq218 qq26 (@Cash.Proof.aj ℝ qq11 qq196 qq140) (@Cash.Proof.azl ℝ _ qq218)) (@Cash.Proof.ajs ℝ _ qq129 qq128)
     (@Cash.Proof.aj ℝ _ qq218 _)) :); have qq447 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq243 qq446 (@Cash.Proof.right1 ℝ _ qq218 _ _ _ qq218 (@Cash.Proof.both ℝ _ qq82 qq81 qq128 qq129 _ _ _ qq272 qq233
     (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ qq218)) :); have qq449 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq379 qq447 qq448 :); (Cash.Proof.hfalse qq449 :) :); (Or.elim
     (Or.imp qq320 qq323 qq324) qq427 qq450 :) :); (Or.elim (Or.imp qq307 qq312 qq313) qq406 qq451 :)
   have qq454 := fun (qq1 : ¬corners A B (wedge q) = qq9) => Or.elim (Or.imp qq62 qq71 (Cash.Proof.neCases _ _ _ qq1)) qq302 qq452
   exact Classical.byContradiction qq454)

def wakes (S : Finset PP) (x y : ℝ) :=
  ∑ q ∈ S, von K q * wedge q x y

omit [NumberField K] in
lemma corners_wakes (c : Cut) (A B : Band) :
    corners A B (wakes K c.rect) = -stubs K c.ps c.js A B := by
  simp only [corners,wakes,stubs,Cut.rect,Finset.sum_product]
  (suffices q0 : ∀ (i : Nat.Primes), @Eq ℝ (@HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ (@Distrib.toAdd ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (@HSub.hSub ℝ ℝ ℝ
     (@instHSub ℝ instField.toDivisionRing.toAddGroupWithOne.toAddGroup.toSub) (@HSub.hSub ℝ ℝ ℝ (@instHSub ℝ instField.toDivisionRing.toAddGroupWithOne.toAddGroup.toSub) (∑ y ∈ c.js, von K (i, y) * wedge (i, y) (u A) (u B))
     (∑ y ∈ c.js, von K (i, y) * wedge (i, y) (v A) (u B))) (∑ y ∈ c.js, von K (i, y) * wedge (i, y) (u A) (v B))) (∑ y ∈ c.js, von K (i, y) * wedge (i, y) (v A) (v B))) (@Neg.neg ℝ (@NegZeroClass.toNeg ℝ (@SubNegZeroMonoid.toNegZeroClass ℝ
     (@SubtractionMonoid.toSubNegZeroMonoid ℝ (@SubtractionCommMonoid.toSubtractionMonoid ℝ (@AddCommGroup.toDivisionAddCommMonoid ℝ instField.toDivisionRing.toAddCommGroup))))) (∑ j ∈ c.js, von K (i, j) * Band.overlapMu A B
     (Nat.cast i.val ^ PNat.val j))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q1 := @Sums.self ℝ instField Nat.Primes (Finset.sum c.ps) (sumSummator c.ps) (fun i => ∑ y ∈ c.js, von K (i, y) * wedge (i, y) (u A) (u B)) True.intro
      have q2 := @Sums.self ℝ instField Nat.Primes (Finset.sum c.ps) (sumSummator c.ps) (fun i => ∑ y ∈ c.js, von K (i, y) * wedge (i, y) (v A) (u B)) True.intro
      have q3 := @Sums.self ℝ instField Nat.Primes (Finset.sum c.ps) (sumSummator c.ps) (fun i => ∑ y ∈ c.js, von K (i, y) * wedge (i, y) (u A) (v B)) True.intro
      have q4 := @Sums.self ℝ instField Nat.Primes (Finset.sum c.ps) (sumSummator c.ps) (fun i => ∑ y ∈ c.js, von K (i, y) * wedge (i, y) (v A) (v B)) True.intro
      exact @Sums.pointwise _ _ _ _ _ _ false (sumEq c.ps) _ _ _ _ (Sums.add _ (Sums.sub _ (Sums.sub _ q1 q2) q3) q4) (@Sums.neg ℝ _ _ _ _ _ _ (@Sums.self ℝ _ _ _ _ _ True.intro)) True.intro q0)); intro p
  (suffices q0 : ∀ (i : ℕ+), @Eq ℝ (@HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ (@Distrib.toAdd ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (@HSub.hSub ℝ ℝ ℝ
     (@instHSub ℝ instField.toDivisionRing.toAddGroupWithOne.toAddGroup.toSub) (@HSub.hSub ℝ ℝ ℝ (@instHSub ℝ instField.toDivisionRing.toAddGroupWithOne.toAddGroup.toSub) (von K (p, i) * wedge (p, i) (u A) (u B)) (von K (p, i) * wedge
     (p, i) (v A) (u B))) (von K (p, i) * wedge (p, i) (u A) (v B))) (von K (p, i) * wedge (p, i) (v A) (v B))) (@Neg.neg ℝ (@NegZeroClass.toNeg ℝ (@SubNegZeroMonoid.toNegZeroClass ℝ (@SubtractionMonoid.toSubNegZeroMonoid ℝ
     (@SubtractionCommMonoid.toSubtractionMonoid ℝ (@AddCommGroup.toDivisionAddCommMonoid ℝ instField.toDivisionRing.toAddCommGroup))))) (von K (p, i) * Band.overlapMu A B (Nat.cast p.val ^ PNat.val i))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q1 := @Sums.self ℝ instField (ℕ+) (Finset.sum c.js) (sumSummator c.js) (fun i => von K (p, i) * wedge (p, i) (u A) (u B)) True.intro
      have q2 := @Sums.self ℝ instField (ℕ+) (Finset.sum c.js) (sumSummator c.js) (fun i => von K (p, i) * wedge (p, i) (v A) (u B)) True.intro
      have q3 := @Sums.self ℝ instField (ℕ+) (Finset.sum c.js) (sumSummator c.js) (fun i => von K (p, i) * wedge (p, i) (u A) (v B)) True.intro
      have q4 := @Sums.self ℝ instField (ℕ+) (Finset.sum c.js) (sumSummator c.js) (fun i => von K (p, i) * wedge (p, i) (v A) (v B)) True.intro
      exact @Sums.pointwise _ _ _ _ _ _ false (sumEq c.js) _ _ _ _ (Sums.add _ (Sums.sub _ (Sums.sub _ q1 q2) q3) q4) (@Sums.neg ℝ _ (ℕ+) _ _ _ _ (@Sums.self ℝ _ (ℕ+) _ _ _ True.intro)) True.intro q0)); intro j
  have e := corners_wedge (p,j) A B
  rw [exp_y] at e
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := von K (p, j)
   let q3 := wedge (p, j) (u A) (u B)
   let q4 := wedge (p, j) (v A) (u B)
   let q5 := q2 * q4
   let q6 := wedge (p, j) (u A) (v B)
   let q7 := q2 * q6
   let q8 := wedge (p, j) (v A) (v B)
   let q9 := q2 * q3 - q5 - q7 + q2 * q8
   let q10 := Band.overlapMu A B (Nat.cast p.val ^ PNat.val j)
   let q11 := q2 * q10
   let q12 := -q11
   let q13 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q14 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q15 := @Cash.Proof.cLeaf ℝ q13 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q13 q4) q15
   let q17 := Cash.Proof.pre q3 1 Cash.Proof.eps
   let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
   let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
   have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q13 q3) q16 (@Cash.Proof.ajs ℝ q13 q18 q19)
   let q21 := Cash.Proof.pre q6 1 Cash.Proof.eps
   have q22 := @Cash.Proof.cLeaf ℝ q13 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q13 q6) q22
   have q24 := @Cash.Proof.aj ℝ q13 (Cash.Proof.node q19 q18) (Cash.Proof.leaf ⟨0, 1, 0⟩ q21)
   have q25 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normSub _ q13 _ _ _ _ _ q20 q23 q24) (@Cash.Proof.normAtom ℝ q13 q8) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q26 := @Cash.Proof.cLeaf ℝ q13 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q27 := @Cash.Proof.cLeaf ℝ q13 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
   let q29 := Cash.Proof.leaf ⟨0, 1, 0⟩ q17
   have q30 := @Cash.Proof.both ℝ _ q19 q18 q28 q29 Cash.Proof.z Cash.Proof.z Cash.Proof.z q26 q27 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q31 := @Cash.Proof.cLeaf ℝ q13 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q32 := Cash.Proof.pre q8 1 Cash.Proof.eps
   have q33 := @Cash.Proof.cLeaf ℝ q13 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q34 := Cash.Proof.both _ _ _ _ _ _ _ q31 q33 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q35 := Cash.Proof.both _ _ _ _ _ _ _ q30 q34 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   let q36 := Cash.Proof.pre q10 1 Cash.Proof.eps
   have q37 := @Cash.Proof.cLeaf ℝ q13 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q13 q10) q37
   let q39 := Cash.Proof.leaf ⟨0, 1, 0⟩ q36
   let q40 := Cash.Proof.node q39 q29
   have q41 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q13 q39 q29) (@Cash.Proof.aj ℝ q13 q28 q40)
   let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
   have q43 := @Cash.Proof.aj ℝ q13 (Cash.Proof.node q28 q40) (Cash.Proof.node q42 (Cash.Proof.leaf ⟨0, 1, 0⟩ q32))
   have q44 := Cash.Proof.normSub _ _ _ _ _ q38 (Cash.Proof.normNeg _ _ _ q25 q35) (Cash.Proof.right0 _ _ _ _ _ q41 q43)
   have q45 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q44 e
   have q46 := @Cash.Proof.preR ℝ _ q2 q36 Cash.Proof.eps q36 1 (@Cash.Proof.epsR ℝ q13 q36)
   have q47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q46 (@Eq.refl Bool true)
   have q48 := @Cash.Proof.preR ℝ _ q2 q17 Cash.Proof.eps q17 1 (@Cash.Proof.epsR ℝ q13 q17)
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q48 (@Eq.refl Bool true)
   let q50 := Cash.Proof.pre q2 1 q36
   let q51 := Cash.Proof.leaf ⟨0, 1, 0⟩ q50
   let q52 := Cash.Proof.pre q2 1 q17
   let q53 := Cash.Proof.leaf ⟨0, 1, 0⟩ q52
   have q54 := Cash.Proof.mulL _ _ _ _ _ _ q47 q49 (@Cash.Proof.aj ℝ q13 q51 q53)
   have q55 := @Cash.Proof.preR ℝ _ q2 q14 Cash.Proof.eps q14 1 (@Cash.Proof.epsR ℝ q13 q14)
   have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q55 (@Eq.refl Bool true)
   let q57 := Cash.Proof.pre q2 1 q14
   let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
   let q59 := Cash.Proof.node q51 q53
   have q60 := Cash.Proof.mulL _ _ _ _ _ _ q56 q54 (@Cash.Proof.ajs ℝ q13 q58 q59)
   have q61 := @Cash.Proof.preR ℝ _ q2 q21 Cash.Proof.eps q21 1 (@Cash.Proof.epsR ℝ q13 q21)
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 (@Eq.refl Bool true)
   have q63 := @Cash.Proof.preR ℝ _ q2 q32 Cash.Proof.eps q32 1 (@Cash.Proof.epsR ℝ q13 q32)
   have q64 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q63 (@Eq.refl Bool true)
   let q65 := Cash.Proof.pre q2 1 q21
   let q66 := Cash.Proof.leaf ⟨1, 0, 0⟩ q65
   let q67 := Cash.Proof.pre q2 1 q32
   let q68 := Cash.Proof.leaf ⟨0, 1, 0⟩ q67
   have q69 := Cash.Proof.mulL _ _ _ _ _ _ q62 q64 (@Cash.Proof.aj ℝ q13 q66 q68)
   have q70 := Cash.Proof.mulL _ _ _ _ _ _ q60 q69 (@Cash.Proof.ajs ℝ _ _ _)
   have q72 := @Cash.Proof.preL ℝ _ q2 Cash.Proof.eps q36 q36 1 (@Cash.Proof.epsL ℝ q13 q36)
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 (@Eq.refl Bool true)
   let q74 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)
   let q75 := Cash.Proof.leaf ⟨1, 0, 0⟩ q50
   have q76 := @Cash.Proof.normMul ℝ _ q2 q10 q74 (Cash.Proof.leaf ⟨1, 0, 0⟩ q36) q75 (@Cash.Proof.normAtom ℝ q13 q2) (@Cash.Proof.normAtom ℝ q13 q10) q73
   have q77 := @Cash.Proof.cLeaf ℝ q13 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q78 := @Cash.Proof.preL ℝ _ q2 Cash.Proof.eps q17 q17 1 (@Cash.Proof.epsL ℝ q13 q17)
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q78 (@Eq.refl Bool true)
   let q80 := Cash.Proof.leaf ⟨1, 0, 0⟩ q52
   have q81 := @Cash.Proof.normMul ℝ _ q2 q3 q74 q18 q80 (@Cash.Proof.normAtom ℝ q13 q2) (@Cash.Proof.normAtom ℝ q13 q3) q79
   have q82 := @Cash.Proof.preL ℝ _ q2 Cash.Proof.eps q14 q14 1 (@Cash.Proof.epsL ℝ q13 q14)
   have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q82 (@Eq.refl Bool true)
   have q84 := @Cash.Proof.normMul ℝ _ q2 q4 q74 q28 q58 (@Cash.Proof.normAtom ℝ q13 q2) (@Cash.Proof.normAtom ℝ q13 q4) q83
   have q85 := @Cash.Proof.cLeaf ℝ q13 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q86 := Cash.Proof.leaf ⟨0, 1, 0⟩ q57
   have q87 := Cash.Proof.normSub _ _ _ _ _ q81 (@Cash.Proof.normNeg ℝ _ q5 q58 q86 q84 q85) (@Cash.Proof.aj ℝ q13 q80 q86)
   have q88 := @Cash.Proof.preL ℝ _ q2 Cash.Proof.eps q21 q21 1 (@Cash.Proof.epsL ℝ q13 q21)
   have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q88 (@Eq.refl Bool true)
   have q90 := @Cash.Proof.normMul ℝ _ q2 q6 q74 q42 q66 (@Cash.Proof.normAtom ℝ q13 q2) (@Cash.Proof.normAtom ℝ q13 q6) q89
   have q91 := @Cash.Proof.cLeaf ℝ q13 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q92 := Cash.Proof.leaf ⟨0, 1, 0⟩ q65
   have q93 := Cash.Proof.normSub _ _ _ _ _ q87 (@Cash.Proof.normNeg ℝ _ q7 q66 q92 q90 q91) (@Cash.Proof.ajs ℝ _ _ q92)
   have q94 := @Cash.Proof.preL ℝ _ q2 Cash.Proof.eps q32 q32 1 (@Cash.Proof.epsL ℝ q13 q32)
   have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q94 (@Eq.refl Bool true)
   let q96 := Cash.Proof.leaf ⟨1, 0, 0⟩ q67
   have q97 := @Cash.Proof.normMul ℝ _ q2 q8 q74 (Cash.Proof.leaf ⟨1, 0, 0⟩ q32) q96 (@Cash.Proof.normAtom ℝ q13 q2) (@Cash.Proof.normAtom ℝ q13 q8) q95
   have q98 := Cash.Proof.normAdd _ _ _ _ _ q93 q97 (@Cash.Proof.left0 ℝ _ q92 _ q96 _ _ (@Cash.Proof.aj ℝ _ q92 q96) (@Cash.Proof.aj ℝ _ _ _))
   have q99 := @Cash.Proof.cLeaf ℝ q13 q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q100 := @Cash.Proof.cLeaf ℝ q13 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q101 := @Cash.Proof.both ℝ _ q92 q96 q66 q68 Cash.Proof.z Cash.Proof.z Cash.Proof.z q99 q100 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q102 := @Cash.Proof.cLeaf ℝ q13 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q103 := @Cash.Proof.cLeaf ℝ q13 q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q104 := @Cash.Proof.both ℝ _ q80 q86 q53 q58 Cash.Proof.z Cash.Proof.z Cash.Proof.z q102 q103 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   let q105 := Cash.Proof.node q92 q96
   let q106 := Cash.Proof.node q66 q68
   have q107 := @Cash.Proof.both ℝ _ q105 (Cash.Proof.node q80 q86) q106 (Cash.Proof.node q53 q58) Cash.Proof.z Cash.Proof.z Cash.Proof.z q101 q104 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q108 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNeg ℝ _ q11 q75 q51 q76 q77) (Cash.Proof.normNeg _ _ _ q98 q107) (@Cash.Proof.right1 ℝ _ q106 _ q51 _ _ (@Cash.Proof.right0 ℝ _ q53 q58 q51 q59 _ (@Cash.Proof.aj ℝ q13 q51 q53)
     (@Cash.Proof.aj ℝ _ q59 q58)) (@Cash.Proof.aj ℝ _ q106 _))
   have q109 := fun (q71 : Cash.Proof.cmp Cash.Proof.Kind.gt q9 q12) => Cash.Proof.certify _ _ _ _ q108 q71
   have q111 := @Cash.Proof.cLeaf ℝ q13 q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q112 := @Cash.Proof.normNeg ℝ _ q12 q51 q75 (@Cash.Proof.normNeg ℝ _ q11 q75 q51 q76 q77) q111
   let q113 := Cash.Proof.node q75 q80
   have q114 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q13 q80 q75) (@Cash.Proof.aj ℝ q13 q113 q86)
   let q115 := Cash.Proof.node q113 q86
   have q116 := Cash.Proof.left1 _ _ _ _ _ q114 (@Cash.Proof.aj ℝ q13 q105 q115)
   have q118 := fun (q110 : Cash.Proof.cmp Cash.Proof.Kind.gt q12 q9) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q98 q112 q116) q110
   let q120 := Cash.Proof.node q59 q58
   have q121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q13 q65) (@Eq.refl Bool true)
   have q122 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q13 q67) (@Eq.refl Bool true)
   have q123 := @Cash.Proof.mulL ℝ _ q66 q68 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q92 q96 q105 q121 q122 (@Cash.Proof.aj ℝ q13 q92 q96)
   have q124 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q13 q50) (@Eq.refl Bool true)
   have q125 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q13 q52) (@Eq.refl Bool true)
   have q126 := @Cash.Proof.mulL ℝ _ q51 q53 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q75 q80 q113 q124 q125 (@Cash.Proof.aj ℝ q13 q75 q80)
   have q127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q13 q57) (@Eq.refl Bool true)
   have q128 := @Cash.Proof.mulL ℝ _ q59 q58 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q113 q86 q115 q126 q127 (@Cash.Proof.aj ℝ q13 q113 q86)
   have q129 := @Cash.Proof.mulL ℝ _ q106 q120 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q105 q115 (Cash.Proof.node q105 q115) q123 q128 (@Cash.Proof.aj ℝ q13 q105 q115)
   have q130 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q45 q70) q129
   have q131 := @Cash.Proof.cLeaf ℝ q13 q67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q132 := @Cash.Proof.both ℝ _ q66 q68 q92 q96 Cash.Proof.z Cash.Proof.z Cash.Proof.z q91 q131 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q133 := @Cash.Proof.cLeaf ℝ q13 q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q134 := @Cash.Proof.both ℝ _ q51 q53 q75 q80 Cash.Proof.z Cash.Proof.z Cash.Proof.z q111 q133 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q135 := @Cash.Proof.both ℝ _ q59 q58 q113 q86 Cash.Proof.z Cash.Proof.z Cash.Proof.z q134 q85 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q136 := @Cash.Proof.both ℝ _ q106 q120 q105 q115 Cash.Proof.z Cash.Proof.z Cash.Proof.z q132 q135 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q138 := fun (q119 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q106 q120)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q119 q130 q136)
   have q141 := fun (q1 : ¬q9 = q12) => have q139 := (Or.resolve_left (Or.imp q109 q118 (Cash.Proof.neCases _ _ _ q1)) q138 :); have q140 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q45 q70) q139 q136 :);
     (Cash.Proof.hfalse q140 :)
   exact Classical.byContradiction q141)

variable {x y t : ℝ}

omit [NumberField K] in
lemma wakes_through (hx : 0 < x) (lo : exp (-t) ≤ y/x) :
    wakes K (through t) x y = x * ramps K (y/x) := by
  rw [wakes, ramps_cut K _ _ lo]
  (suffices q0 : ∀ (i : PP), @Eq ℝ (von K i * wedge i x y) (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ (@Distrib.toMul ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) x (von K i * max (rexp (-PP.y i) - y / x) 0)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q1 := @Sums.self ℝ instField PP (Finset.sum (through t)) (sumSummator (through t)) (fun i => von K i * wedge i x y) True.intro
      exact @Sums.pointwise _ _ _ _ _ _ false (sumEq (through t)) _ _ _ _ q1 (@Sums.mul_left ℝ _ _ _ _ x _ _ (@Sums.self ℝ _ _ _ _ _ True.intro)) True.intro q0))
  intro q
  rw [mul_left_comm x, mul_max_of_nonneg _ _ hx.le, mul_zero, mul_sub,
    mul_div_cancel₀ _ hx.ne', wedge,mul_comm x]

omit [NumberField K] in
lemma wakes_rect (R : Finset PP) (hx : 0 < x) (lo : exp (-t) ≤ y/x) :
    x * ramps K (y/x) = wakes K R x y + wakes K (through t \ R) x y := by
  rw [← wakes_through K hx lo,wakes,wakes,wakes,
    ← Finset.sum_union disjoint_sdiff_self_right,Finset.union_sdiff_self_eq_union]
  apply Finset.sum_subset Finset.subset_union_right
  intro q _ hq
  rw [mem_through, not_le] at hq
  have le := (le_div_iff₀ hx).mp ((exp_le_exp.mpr (neg_le_neg hq.le)).trans lo)
  rw [wedge,max_eq_right (sub_nonpos.mpr le),mul_zero]

def bill (S : Finset PP) := ∑ q ∈ S, von K q

omit [NumberField K] in
lemma wakes_sub (S : Finset PP) (x : ℝ) (hy : 0 < y) :
    |wakes K S x y - wakes K S x 0| ≤ bill K S * y := by
  unfold wakes bill
  apply abs_le.mpr
  constructor <;> (first
                   | (suffices q0 : ∀ (i : PP), @LE.le ℝ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLE (@Neg.neg ℝ (@NegZeroClass.toNeg ℝ (@SubNegZeroMonoid.toNegZeroClass ℝ (@SubtractionMonoid.toSubNegZeroMonoid ℝ (@SubtractionCommMonoid.toSubtractionMonoid ℝ (@AddCommGroup.toDivisionAddCommMonoid ℝ instField.toDivisionRing.toAddCommGroup))))) (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ (@Distrib.toMul ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (von K i) y)) (@HSub.hSub ℝ ℝ ℝ (@instHSub ℝ instField.toDivisionRing.toAddGroupWithOne.toAddGroup.toSub) (von K i * wedge i x y) (von K i * wedge i x 0)) from (by
                         set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1
                         have q1 := @Sums.self ℝ instField PP (Finset.sum S) (sumSummator S) (fun i => von K i) True.intro
                         exact @Sums.pointwise _ _ _ _ _ _ false (sumLe S) _ _ _ _ (Sums.neg _ (Sums.mul_right _ y q1)) (@Sums.sub ℝ _ _ _ _ _ _ _ _ (@Sums.self ℝ _ _ _ _ _ True.intro) (@Sums.self ℝ _ _ _ _ _ True.intro)) True.intro q0))
                   | (suffices q0 : ∀ (i : PP), @LE.le ℝ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLE (@HSub.hSub ℝ ℝ ℝ (@instHSub ℝ instField.toDivisionRing.toAddGroupWithOne.toAddGroup.toSub) (von K i * wedge i x y) (von K i * wedge i x 0)) (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ (@Distrib.toMul ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (von K i) y) from (by
                         set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1
                         have q1 := @Sums.self ℝ instField PP (Finset.sum S) (sumSummator S) (fun i => von K i) True.intro
                         exact @Sums.pointwise _ _ _ _ _ _ false (sumLe S) _ _ _ _ (@Sums.sub ℝ _ _ _ _ _ _ _ _ (@Sums.self ℝ _ _ _ _ _ True.intro) (@Sums.self ℝ _ _ _ _ _ True.intro)) (Sums.mul_right _ y q1) True.intro q0))) <;>
                                intro q <;> (first
                                             | (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qqi1
                                                let qq2 := von K q
                                                let qq3 := qq2 * wedge q x y - qq2 * wedge q x 0
                                                let qq4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                let qq5 := Cash.Proof.pre qq2 1 Cash.Proof.eps
                                                have qq6 := @Cash.Proof.cLeaf ℝ qq4 qq5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have qq8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq4) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                                have qq9 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq5)
                                                have qq10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) qq8 qq9
                                                have qq11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq10 (@von_nonneg K qqi1 q)
                                                have qq12 := @Cash.Proof.cLeaf ℝ qq4 qq5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                let qq13 := rexp (-PP.y q)
                                                let qq14 := qq13 * x - 0
                                                let qq15 := Cash.Proof.pre (max qq14 0) 1 Cash.Proof.eps
                                                have qq16 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq15)
                                                have qq17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq16 (@Eq.refl Bool true)
                                                have qq19 := @Cash.Proof.epsR ℝ qq4 (Cash.Proof.pre qq2 1 qq15)
                                                have qq20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq19 (@Eq.refl Bool true)
                                                have qq21 := @Cash.Proof.epsL ℝ qq4 (Cash.Proof.pre y 1 Cash.Proof.eps)
                                                have qq22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq2 _ _ _ 1 qq21) rfl
                                                have qq23 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) (@Cash.Proof.normAtom ℝ qq4 y) qq22
                                                have qq24 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre qq2 1 (Cash.Proof.pre y 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have qq25 := @Cash.Proof.normAtom ℝ qq4 (max (qq13 * x - y) 0)
                                                have qq26 := @Cash.Proof.epsL ℝ qq4 (Cash.Proof.pre (max (qq13 * x - y) 0) 1 Cash.Proof.eps)
                                                have qq27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq2 _ _ _ 1 qq26) (@Eq.refl Bool true)
                                                have qq28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) qq25 qq27
                                                have qq29 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) (@Cash.Proof.normAtom ℝ _ _) qq17
                                                have qq30 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre qq2 1 qq15) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have qq31 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 1 (Cash.Proof.pre (max (qq13 * x - y) 0) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                  (Cash.Proof.pre qq2 1 qq15))
                                                have qq32 := Cash.Proof.normSub _ _ _ _ _ qq28 (Cash.Proof.normNeg _ _ _ qq29 qq30) qq31
                                                have qq33 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre qq2 1 (Cash.Proof.pre (max (qq13 * x - y) 0) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have qq34 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre qq2 1 qq15) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have qq35 := Cash.Proof.both _ _ _ _ _ _ _ qq33 qq34 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                                have qq36 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ qq23 qq24) (Cash.Proof.normNeg qq3 _ _ qq32 qq35) (@Cash.Proof.aj ℝ _ _ _)
                                                have qq38 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
                                                have qq39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 y) qq8 qq38
                                                have qq40 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq39 hy
                                                have qq41 := And.right (@Cash.Rules.max_rule ℝ qq4 (qq13 * x - y) 0)
                                                have qq42 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ qq25 qq8 (@Cash.Proof.azr ℝ _ _)) (And.left qq41)
                                                have qq43 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq11 qq40 qq22) (Cash.Proof.hmul _ _ _ _ _ qq11 qq42 qq27) (@Cash.Proof.aj ℝ _ _ _)
                                                let qq49 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq13 1 Cash.Proof.eps)
                                                let qq50 := Cash.Proof.pre x 1 Cash.Proof.eps
                                                have qq51 := @Cash.Proof.cLeaf ℝ qq4 qq50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                let qq54 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq15
                                                have qq55 := And.left (And.right (@Cash.Rules.max_rule ℝ qq4 qq14 0))
                                                have qq56 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) qq8 (@Cash.Proof.azr ℝ _ _)) qq55
                                                have qq57 := @Cash.Proof.cLeaf ℝ qq4 qq15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have qq58 := Cash.Proof.preR qq2 _ _ _ 1 (@Cash.Proof.epsR ℝ qq4 qq15)
                                                have qq59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq58 rfl
                                                let qq65 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq15
                                                let qq67 := max qq14 0
                                                have qq68 := Cash.Proof.preL qq13 _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq50)
                                                have qq69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq68 rfl
                                                have qq70 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq13) (@Cash.Proof.normAtom ℝ qq4 x) qq69
                                                have qq71 := Cash.Proof.normSub _ _ _ _ _ qq70 qq8 (@Cash.Proof.azr ℝ _ _)
                                                have qq72 := Cash.Proof.normSub _ _ _ _ _ qq71 (@Cash.Proof.normNeg ℝ _ _ qq65 qq54 (@Cash.Proof.normAtom ℝ _ _) qq57) (@Cash.Proof.ajs ℝ _ _ qq54)
                                                have qq74 := fun (qq66 : qq67 = qq14) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq72 qq66
                                                have qq77 := fun (qq75 : qq67 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ qq54 qq54 (@Cash.Proof.normZero ℝ qq4) (@Cash.Proof.normNeg ℝ _ _ qq65 qq54
                                                  (@Cash.Proof.normAtom ℝ _ _) qq57) (@Cash.Proof.azl ℝ _ qq54)) qq75
                                                have qq78 := And.right (And.right (@Cash.Rules.max_rule ℝ qq4 qq14 0))
                                                have qq80 := @Cash.Proof.cLeaf ℝ qq4 qq15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have qq83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq68 rfl
                                                have qq84 := @Cash.Proof.aj ℝ qq4 qq65 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq13 1 qq50))
                                                have qq86 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre qq13 1 qq50) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have qq87 := Cash.Proof.both _ _ _ _ _ _ _ qq80 qq86 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                                let qq94 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq13 1 Cash.Proof.eps)
                                                have qq99 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre qq13 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have qq101 := @Cash.Proof.epsR ℝ qq4 (Cash.Proof.pre qq13 1 qq50)
                                                have qq102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq101 (@Eq.refl Bool true)
                                                have qq109 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have qq110 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 y) qq109
                                                have qq111 := Cash.Proof.normSub _ _ _ _ _ qq70 qq110 (@Cash.Proof.aj ℝ _ _ _)
                                                have qq112 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have qq113 := Cash.Proof.both _ _ _ _ _ _ _ qq86 qq112 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                                have qq114 := Cash.Proof.normSub _ _ _ _ _ qq25 (Cash.Proof.normNeg _ _ _ qq111 qq113) (@Cash.Proof.aj ℝ _ _ _)
                                                have qq115 := And.left (@Cash.Rules.max_rule ℝ qq4 (qq13 * x - y) 0)
                                                have qq116 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq114 qq115
                                                have qq117 := @Cash.Proof.epsL ℝ qq4 (Cash.Proof.pre qq13 1 qq50)
                                                have qq118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL qq2 _ _ _ 1 qq117) (@Eq.refl Bool true)
                                                have qq119 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq2 1 (Cash.Proof.pre qq13 1 qq50))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 1
                                                  (Cash.Proof.pre y 1 Cash.Proof.eps)))
                                                have qq120 := Cash.Proof.mulR _ _ _ _ _ _ qq27 (Cash.Proof.mulR _ _ _ _ _ _ qq118 qq22 qq119) (@Cash.Proof.ajs ℝ _ _ _)
                                                have qq122 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ qq14 qq65 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ qq14 _ _ qq71 qq86) qq84) (And.left
                                                  (@Cash.Rules.max_rule ℝ qq4 qq14 0))
                                                have qq126 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq15) rfl
                                                have qq128 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preR ℝ _ qq2 _ _ _ 1 qq101) rfl
                                                have qq129 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 1 qq15)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq2 1 (Cash.Proof.pre qq13 1 qq50)))
                                                have qq131 := @Cash.Proof.epsR ℝ qq4 (Cash.Proof.pre qq2 1 (Cash.Proof.pre qq13 1 qq50))
                                                have qq132 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq131 (@Eq.refl Bool true)
                                                have qq133 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 1 (Cash.Proof.pre qq13 1 qq50))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq2 1 qq15))
                                                have qq138 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre qq13 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have qq144 := @Cash.Proof.cLeaf ℝ qq4 qq50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have qq150 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq68 rfl
                                                have qq158 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq68 rfl
                                                have qq159 := Cash.Proof.right1 _ _ _ _ _ qq86 (@Cash.Proof.azr ℝ qq4 qq65)
                                                have qq174 := fun (qq1 : ¬-(qq2 * y) ≤ qq3) => have qq37 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq36 (Cash.Proof.negLE _ _ _ qq1) :);
                                                  have qq44 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq37 qq43 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                  (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) :); have qq46 := (fun (qq7 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf
                                                  ⟨0, 1, 0⟩ qq5)) => have qq18 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ qq11 qq7 qq12) qq17 :); have qq45 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                                                  (Cash.Proof.heqMul _ _ _ qq18 qq20) qq44 qq34 :); (Cash.Proof.hfalse qq45 :) :); have qq172 := (fun (qq47 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ qq5)) =>
                                                  have qq61 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq37 (@Cash.Proof.hadd ℝ _ _ _ _ _ _ (@Cash.Proof.hmul ℝ _ _ _ _ _ _ qq47 qq40 qq22) (Cash.Proof.hmul _ _ _ _ _ qq11 qq42 qq27)
                                                  (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
                                                  (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) :); have qq63 := (fun (qq53 : Cash.Proof.Holds Cash.Proof.Kind.ge qq54) => have qq60 := (Cash.Proof.heqMul _ _ _
                                                  (Cash.Proof.heq _ _ qq56 qq53 qq57) qq59 :); have qq62 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ qq60 qq20) qq61 qq34 :); (Cash.Proof.hfalse qq62 :) :);
                                                  have qq142 := (fun (qq48 : Cash.Proof.Holds Cash.Proof.Kind.ge qq49) => have qq91 := (fun (qq52 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ qq50)) => have qq89 := (fun
                                                  (qq64 : Cash.Proof.Holds Cash.Proof.Kind.gt qq65) => have qq82 := (fun (qq79 : Cash.Proof.Holds Cash.Proof.Kind.eq qq54) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq79 qq64 qq80) :);
                                                  have qq85 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq64 (Cash.Proof.hmul _ _ _ _ _ qq48 qq52 qq83) qq84 :); have qq88 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Or.resolve_right
                                                  (Or.imp qq74 qq77 qq78) qq82) qq85 qq87 :); (Cash.Proof.hfalse qq88 :) :); (Or.elim (Cash.Proof.branchWeak _ _ qq80) qq63 qq89 :) :); have qq107 := (fun
                                                  (qq93 : Cash.Proof.Holds Cash.Proof.Kind.ge qq94) => have qq100 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ qq48 qq93 qq99) qq69 :); have qq105 := (fun
                                                  (qq95 : Cash.Proof.Holds Cash.Proof.Kind.gt qq65) => have qq98 := (fun (qq96 : Cash.Proof.Holds Cash.Proof.Kind.eq qq54) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq96 qq95 qq80) :);
                                                  have qq103 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq100 qq102) qq95 (@Cash.Proof.ajs ℝ _ _ qq65) :); have qq104 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                                                  (Or.resolve_right (Or.imp qq74 qq77 qq78) qq98) qq103 qq87 :); (Cash.Proof.hfalse qq104 :) :); (Or.elim (Cash.Proof.branchWeak _ _ qq80) qq63 qq105 :) :); have qq140 := (fun
                                                  (qq92 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ qq50)) => have qq137 := (fun (qq108 : Cash.Proof.Holds Cash.Proof.Kind.gt qq49) =>
                                                  have qq123 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (@Cash.Proof.hmul ℝ _ _ _ qq49 _ _ qq108 qq92 qq69) qq122 (@Cash.Proof.right1 ℝ _ qq65 _ _ _ qq65 qq86
                                                  (@Cash.Proof.azr ℝ _ qq65)) :); have qq125 := (fun (qq121 : Cash.Proof.Holds Cash.Proof.Kind.eq qq54) => have qq124 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq121 qq123 qq80 :);
                                                  (Cash.Proof.hfalse qq124 :) :); have qq127 := (Cash.Proof.heqMul _ _ _ (Or.resolve_right (Or.imp qq74 qq77 qq78) qq125) (Cash.Proof.mulL _ _ _ _ _ _ qq126 qq102 qq84) :);
                                                  have qq130 := (Cash.Proof.heqMul _ _ _ qq127 (Cash.Proof.mulL _ _ _ _ _ _ qq59 qq128 qq129) :); have qq134 := (Cash.Proof.heqMul _ _ _ qq130
                                                  (Cash.Proof.mulL _ _ _ _ _ _ qq132 qq20 qq133) :); have qq135 := (Cash.Proof.hadd _ _ _ _ _ qq134 qq37 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                                  (@Cash.Proof.right1 ℝ _ _ _ _ _ _ qq34 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have qq136 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _
                                                  (Cash.Proof.hmul _ _ _ _ _ qq11 qq116 qq120) qq135 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) qq24
                                                  (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) qq33 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) :); (Cash.Proof.hfalse qq136 :) :); (Or.elim (Cash.Proof.branchWeak _ _ qq138) qq107 qq137 :) :); (Or.elim
                                                  (Cash.Proof.branchWeak _ _ qq51) qq91 qq140 :) :); have qq170 := (fun (qq143 : Cash.Proof.Holds Cash.Proof.Kind.gt qq94) => have qq155 := (fun (qq145 : Cash.Proof.Holds Cash.Proof.Kind.ge
                                                  (Cash.Proof.leaf ⟨1, 0, 0⟩ qq50)) => have qq153 := (fun (qq146 : Cash.Proof.Holds Cash.Proof.Kind.gt qq65) => have qq149 := (fun (qq147 : Cash.Proof.Holds Cash.Proof.Kind.eq qq54) =>
                                                  Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq147 qq146 qq80) :); have qq151 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq146 (Cash.Proof.hmul _ _ _ _ _ qq143 qq145 qq150) qq84 :);
                                                  have qq152 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Or.resolve_right (Or.imp qq74 qq77 qq78) qq149) qq151 qq87 :); (Cash.Proof.hfalse qq152 :) :); (Or.elim
                                                  (Cash.Proof.branchWeak _ _ qq80) qq63 qq153 :) :); have qq168 := (fun (qq156 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨0, 1, 0⟩ qq50)) =>
                                                  have qq160 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq143 qq156 qq158) qq122 qq159 :); have qq162 := (fun
                                                  (qq157 : Cash.Proof.Holds Cash.Proof.Kind.eq qq54) => have qq161 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq157 qq160 qq80 :); (Cash.Proof.hfalse qq161 :) :);
                                                  have qq163 := (Cash.Proof.heqMul _ _ _ (Or.resolve_right (Or.imp qq74 qq77 qq78) qq162) (Cash.Proof.mulL _ _ _ _ _ _ qq126 qq102 qq84) :); have qq164 := (Cash.Proof.heqMul _ _ _ qq163
                                                  (Cash.Proof.mulL _ _ _ _ _ _ qq59 qq128 qq129) :); have qq165 := (Cash.Proof.heqMul _ _ _ qq164 (Cash.Proof.mulL _ _ _ _ _ _ qq132 qq20 qq133) :);
                                                  have qq166 := (Cash.Proof.hadd _ _ _ _ _ qq165 qq37 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ qq34 (@Cash.Proof.azr ℝ _ _))
                                                  (@Cash.Proof.aj ℝ _ _ _)) :); have qq167 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq11 qq116 qq120) qq166
                                                  (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) qq24 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) qq33
                                                  (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) :); (Cash.Proof.hfalse qq167 :) :); (Or.elim (Cash.Proof.branchWeak _ _ qq144) qq155 qq168 :) :); (Or.elim
                                                  (Cash.Proof.branchWeak _ _ qq99) qq142 qq170 :) :); (Or.elim (Cash.Proof.branchWeak _ _ qq6) qq46 qq172 :)
                                                exact Classical.byContradiction qq174)
                                             | (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qqi1
                                                let qq2 := von K q
                                                let qq3 := qq2 * wedge q x y - qq2 * wedge q x 0
                                                let qq5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                let qq6 := rexp (-PP.y q) * x
                                                let qq7 := qq6 - y
                                                let qq8 := max qq7 0
                                                let qq9 := Cash.Proof.pre qq8 1 Cash.Proof.eps
                                                let qq10 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq9
                                                have qq11 := And.left (And.right (@Cash.Rules.max_rule ℝ qq5 qq7 0))
                                                have qq12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq8 _ _ _ _ (@Cash.Proof.normAtom ℝ _ qq8) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                  (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) qq11
                                                have qq13 := @Cash.Proof.cLeaf ℝ qq5 qq9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have qq14 := Cash.Proof.preR qq2 _ _ _ 1 (@Cash.Proof.epsR ℝ qq5 qq9)
                                                have qq15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq14 rfl
                                                let qq17 := Cash.Proof.pre qq2 1 qq9
                                                have qq18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq17) (@Eq.refl Bool true)
                                                have qq19 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL ℝ qq5 qq9)
                                                have qq20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq19 rfl
                                                let qq21 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq9
                                                let qq22 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq17
                                                have qq23 := @Cash.Proof.normMul ℝ _ qq2 qq8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 1 Cash.Proof.eps)) qq21 qq22 (@Cash.Proof.normAtom ℝ qq5 qq2) (@Cash.Proof.normAtom ℝ qq5 qq8) qq20
                                                let qq24 := max (qq6 - 0) 0
                                                let qq25 := Cash.Proof.pre qq24 1 Cash.Proof.eps
                                                have qq26 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL ℝ qq5 qq25)
                                                have qq27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq26 (@Eq.refl Bool true)
                                                have qq28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq2) (@Cash.Proof.normAtom ℝ qq5 qq24) qq27
                                                let qq29 := Cash.Proof.pre qq2 1 qq25
                                                have qq30 := @Cash.Proof.cLeaf ℝ qq5 qq29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have qq31 := Cash.Proof.normSub _ _ _ _ _ qq23 (Cash.Proof.normNeg _ _ _ qq28 qq30) (@Cash.Proof.ajs ℝ _ qq22 _)
                                                let qq32 := Cash.Proof.pre y 1 Cash.Proof.eps
                                                have qq33 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL ℝ qq5 qq32)
                                                have qq34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq33 rfl
                                                have qq35 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq2) (@Cash.Proof.normAtom ℝ qq5 y) qq34
                                                let qq36 := Cash.Proof.pre qq2 1 qq32
                                                have qq37 := @Cash.Proof.cLeaf ℝ qq5 qq36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have qq38 := Cash.Proof.normSub qq3 _ _ _ _ qq31 (Cash.Proof.normNeg _ _ _ qq35 qq37) (@Cash.Proof.left1 ℝ _ _ qq22 _ _ _ (@Cash.Proof.ajs ℝ _ qq22 _) (@Cash.Proof.aj ℝ _ _ _))
                                                have qq40 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq5) (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                have qq41 := @Cash.Proof.azr ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 1 Cash.Proof.eps))
                                                have qq42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq2) qq40 qq41
                                                have qq43 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq42 (@von_nonneg K qqi1 q)
                                                have qq44 := And.right (@Cash.Rules.max_rule ℝ qq5 (qq6 - 0) 0)
                                                have qq45 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq24 _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq24) qq40 (@Cash.Proof.azr ℝ _ _)) (And.left qq44)
                                                let qq46 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq32
                                                have qq47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 y) qq40 (@Cash.Proof.azr ℝ qq5 qq46)
                                                have qq48 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq47 hy
                                                have qq49 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq43 qq45 qq27) (Cash.Proof.hmul _ _ _ _ _ qq43 qq48 qq34) (@Cash.Proof.aj ℝ _ _ _)
                                                have qq51 := @Cash.Proof.cLeaf ℝ qq5 qq17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have qq55 := @Cash.Proof.epsL ℝ qq5 (Cash.Proof.pre x 1 Cash.Proof.eps)
                                                have qq56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (rexp (-PP.y q)) _ _ _ 1 qq55) rfl
                                                have qq57 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 (rexp (-PP.y q))) (@Cash.Proof.normAtom ℝ qq5 x) qq56
                                                have qq58 := Cash.Proof.normSub _ _ _ _ _ qq57 qq40 (@Cash.Proof.azr ℝ _ _)
                                                let qq59 := Cash.Proof.pre (rexp (-PP.y q)) 1 (Cash.Proof.pre x 1 Cash.Proof.eps)
                                                have qq60 := @Cash.Proof.cLeaf ℝ qq5 qq59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have qq61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq24) (Cash.Proof.normNeg _ _ _ qq58 qq60) (@Cash.Proof.ajs ℝ _ _ _)
                                                have qq62 := And.left (@Cash.Rules.max_rule ℝ qq5 (qq6 - 0) 0)
                                                have qq63 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq61 qq62
                                                have qq64 := @Cash.Proof.preL ℝ _ qq2 Cash.Proof.eps qq59 qq59 1 (@Cash.Proof.epsL ℝ qq5 qq59)
                                                have qq65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq64 (@Eq.refl Bool true)
                                                let qq66 := Cash.Proof.pre qq2 1 qq59
                                                let qq67 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq66
                                                have qq68 := @Cash.Proof.aj ℝ qq5 qq67 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq29)
                                                have qq69 := Cash.Proof.hmul _ _ _ _ _ qq43 qq63 (Cash.Proof.mulR _ _ _ _ _ _ qq65 qq27 qq68)
                                                let qq71 := max qq7 0
                                                have qq72 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq8) qq13
                                                have qq73 := @Cash.Proof.cLeaf ℝ qq5 qq32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have qq74 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq5 y) qq73
                                                have qq75 := Cash.Proof.normSub _ _ _ _ _ qq57 qq74 (@Cash.Proof.ajs ℝ _ _ _)
                                                have qq76 := @Cash.Proof.ajs ℝ qq5 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq32) qq10
                                                have qq77 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq32)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq59)
                                                have qq78 := Cash.Proof.normSub _ _ _ _ _ qq75 qq72 (Cash.Proof.left0 _ _ _ _ _ qq76 qq77)
                                                have qq80 := fun (qq70 : qq71 = qq7) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq78 qq70
                                                have qq82 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq5) qq72 (@Cash.Proof.azl ℝ qq5 qq10)
                                                have qq84 := fun (qq81 : qq71 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq82 qq81
                                                have qq85 := And.right (And.right (@Cash.Rules.max_rule ℝ qq5 qq7 0))
                                                have qq87 := @Cash.Proof.cLeaf ℝ qq5 qq9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have qq90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq59) (@Eq.refl Bool true)
                                                have qq91 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq9) rfl
                                                have qq92 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq32) rfl
                                                have qq93 := Cash.Proof.mulL _ _ _ _ _ _ qq91 qq92 (@Cash.Proof.aj ℝ qq5 qq21 qq46)
                                                have qq94 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq21 qq46) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq59)
                                                have qq96 := Cash.Proof.preR qq2 _ _ _ 1 (@Cash.Proof.epsR ℝ qq5 qq59)
                                                have qq97 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq96 rfl
                                                have qq98 := Cash.Proof.preR qq2 _ _ _ 1 (@Cash.Proof.epsR ℝ qq5 qq32)
                                                have qq99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq98 rfl
                                                have qq100 := Cash.Proof.mulL _ _ _ _ _ _ qq15 qq99 (@Cash.Proof.ajs ℝ _ qq22 _)
                                                have qq101 := @Cash.Proof.ajs ℝ qq5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq36) qq22) qq67
                                                have qq103 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq66) (@Eq.refl Bool true)
                                                have qq104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq36) rfl
                                                have qq105 := Cash.Proof.mulL _ _ _ _ _ _ qq104 qq18 (@Cash.Proof.aj ℝ _ _ _)
                                                let qq106 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq66
                                                have qq107 := @Cash.Proof.aj ℝ qq5 qq106 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq36) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq17))
                                                let qq109 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq29
                                                have qq110 := @Cash.Proof.aLeaf ℝ qq5 qq36 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                let qq111 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq36
                                                have qq112 := Cash.Proof.both _ _ _ _ _ _ _ qq110 qq51 (@Cash.Proof.azr ℝ qq5 qq111)
                                                let qq113 := Cash.Proof.node qq106 qq109
                                                have qq114 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq106 qq109) qq112 (@Cash.Proof.aj ℝ qq5 qq113 qq111)
                                                have qq115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq36) rfl
                                                have qq116 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq43 qq48 qq34) (@Cash.Proof.hpos ℝ qq5 (⟨2, 0, 0⟩) rfl) qq115
                                                have qq117 := @Cash.Proof.cLeaf ℝ qq5 qq36 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                have qq118 := @Cash.Proof.left1 ℝ _ qq113 qq111 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq36) Cash.Proof.z qq113 qq117 (@Cash.Proof.azr ℝ qq5 qq113)
                                                have qq123 := fun (qq1 : ¬qq3 ≤ qq2 * y) => have qq39 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq38 (Cash.Proof.negLE _ _ _ qq1) :);
                                                  have qq50 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq39 qq49 (@Cash.Proof.both ℝ _ _ _ _ _ _ qq22 qq22 (@Cash.Proof.cLeaf ℝ _ qq29 _ _ (@Eq.refl Bool true))
                                                  (@Cash.Proof.left0 ℝ _ _ qq22 _ _ qq22 (@Cash.Proof.cLeaf ℝ _ qq36 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ qq22)) (@Cash.Proof.azl ℝ _ qq22)) :); have qq53 := (fun
                                                  (qq4 : Cash.Proof.Holds Cash.Proof.Kind.ge qq10) => have qq16 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ qq12 qq4 qq13) qq15 :); have qq52 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                                                  (Cash.Proof.heqMul _ _ _ qq16 qq18) qq50 qq51 :); (Cash.Proof.hfalse qq52 :) :); have qq121 := (fun (qq54 : Cash.Proof.Holds Cash.Proof.Kind.gt qq21) => have qq89 := (fun
                                                  (qq86 : Cash.Proof.Holds Cash.Proof.Kind.eq qq10) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq86 qq54 qq87) :); have qq95 := (Cash.Proof.heqMul _ _ _ (Or.resolve_right
                                                  (Or.imp qq80 qq84 qq85) qq89) (Cash.Proof.mulL _ _ _ _ _ _ qq93 qq90 qq94) :); have qq102 := (Cash.Proof.heqMul _ _ _ qq95 (Cash.Proof.mulL _ _ _ _ _ _ qq100 qq97 qq101) :);
                                                  have qq108 := (Cash.Proof.heqMul _ _ _ qq102 (Cash.Proof.mulL _ _ _ _ _ _ qq103 qq105 qq107) :); have qq119 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _
                                                  (Cash.Proof.hadd _ _ _ _ _ qq108 qq39 qq114) qq116 qq118 :); have qq120 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq69 qq119
                                                  (@Cash.Proof.both ℝ _ qq67 _ qq106 qq109 _ _ _ (@Cash.Proof.cLeaf ℝ _ qq66 _ _ (@Eq.refl Bool true)) qq30 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)) :); (Cash.Proof.hfalse qq120 :) :);
                                                  (Or.elim (@Cash.Proof.branchWeak ℝ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) qq53 qq121 :)
                                                exact Classical.byContradiction qq123))

variable (L : Type) [Field L] [NumberField L]

def clean (j : ℝ) : Cut := ⟨(cut j).unram L,(cut j).js⟩

variable [IsGalois ℚ K]

lemma bill_clean :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {j t : ℝ}, 0 ≤ t → t ≤ 2*j →
      bill K (through t \ (clean L j).rect) ≤ C*t := by
  obtain ⟨s,hs⟩ := out_finset (cofinite_unram L)
  refine ⟨s.card * d K,by (set_option backward.isDefEq.respectTransparency false in
                           rename_i qi1 qi2 _ _ _
                           let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                           have q3 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                             (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q2 (Finset.card s))
                           have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                           have q5 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d K) 1 Cash.Proof.eps))
                           have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (d K)) q4 q5
                           have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 (@d_pos _ _ qi2)
                           have q8 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (d K) 1 Cash.Proof.eps)
                           have q9 := Cash.Proof.preL (Nat.cast (Finset.card s)) _ _ _ 1 q8
                           have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
                           have q11 := @Cash.Proof.normAtom ℝ q2 (Nat.cast (Finset.card s))
                           have q12 := Cash.Proof.normMul _ _ _ _ _ q11 (@Cash.Proof.normAtom ℝ q2 (d K)) q10
                           have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast (Finset.card s)) 1 (Cash.Proof.pre (d K) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q14 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast (Finset.card s)) 1 (Cash.Proof.pre (d K) 1 Cash.Proof.eps)))
                           have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q12 q13) q14
                           have q18 := fun (q1 : ¬0 ≤ Nat.cast (Finset.card s) * d K) => have q16 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q15 (Cash.Proof.negLE _ _ _ q1) :); have q17 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _
                             (Cash.Proof.hmul _ _ _ _ _ q3 q7 q10) q16 q13 :); (Cash.Proof.hfalse q17 :)
                           exact Classical.byContradiction q18),?_⟩
  intro j t ht le
  have map : ∀ q ∈ through t \ (clean L j).rect, q.p ∈ s := by
    intro q hq
    obtain ⟨q1,q2⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨q3,q4⟩ := Finset.mem_product.mp (cut_yes ((mem_through.mp q1).trans le))
    exact of_not_not fun bad => q2 (Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨q3, hs q.p bad⟩, q4⟩)
  rw [bill, ← Finset.sum_fiberwise_of_maps_to map,mul_assoc, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun p _ => von_sum_one K ht p _ (fun q h => ?_)
  obtain ⟨hq,e⟩ := Finset.mem_filter.mp h
  exact ⟨e,mem_through.mp (Finset.mem_sdiff.mp hq).1⟩

def blemish (j t : ℝ) (x y : ℝ) :=
  glass K x y -
    (x-y)*(log y-log x+offsetTerm K) -
    d K / 2 * x * arch (k K) 0 -
    wakes K (clean L j).rect x y -
    wakes K (through t \ (clean L j).rect) x 0

omit [IsGalois ℚ K] in
lemma corners_blemish (A B : Band) (j t : ℝ) :
    corners A B (blemish K L j t) =
      corners A B (glass K) - (pole A B - stubs K ((cut j).unram L) (cut j).js A B) := by
  have h : corners A B (wakes K (clean L j).rect) = -stubs K ((cut j).unram L) (cut j).js A B :=
    corners_wakes K (clean L j) A B
  rw [pole,mu_eq,mu_eq,ell_logs,ell_logs]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   let q2 := corners A B (blemish K L j t)
   let q3 := log (u A)
   let q4 := log (v A)
   let q5 := log (u B)
   let q6 := stubs K (Cut.unram (cut j) L) (cut j).js A B
   let q7 := corners A B (glass K) - ((q3 - q4) * (u B - v B) + (q5 - log (v B)) * (u A - v A) - q6)
   let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q9 := Cut.rect (clean L j)
   have q10 := @Cash.Proof.normAtom ℝ q8 (wakes K q9 (u A) (u B))
   let q11 := wakes K q9 (v A) (u B)
   let q12 := Cash.Proof.pre q11 1 Cash.Proof.eps
   have q13 := @Cash.Proof.cLeaf ℝ q8 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q11) q13
   let q15 := Cash.Proof.pre (wakes K q9 (u A) (u B)) 1 Cash.Proof.eps
   let q16 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
   let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
   have q18 := Cash.Proof.normSub _ _ _ _ _ q10 q14 (@Cash.Proof.ajs ℝ q8 q16 q17)
   let q19 := wakes K q9 (u A) (v B)
   let q20 := Cash.Proof.pre q19 1 Cash.Proof.eps
   have q21 := @Cash.Proof.cLeaf ℝ q8 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q19) q21
   let q23 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
   let q24 := Cash.Proof.node q23 q17
   have q25 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q17 q23) (@Cash.Proof.aj ℝ q8 q24 q16)
   let q26 := wakes K q9 (v A) (v B)
   have q27 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normSub _ q8 _ _ _ _ _ q18 q22 q25) (@Cash.Proof.normAtom ℝ q8 q26) (@Cash.Proof.left0 ℝ _ q24 q16 _ _ _ (@Cash.Proof.ajs ℝ _ q24 _) (@Cash.Proof.aj ℝ _ _ q16))
   have q28 := @Cash.Proof.cLeaf ℝ q8 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q29 := Cash.Proof.pre q26 1 Cash.Proof.eps
   have q30 := @Cash.Proof.cLeaf ℝ q8 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q31 := @Cash.Proof.cLeaf ℝ q8 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q32 := @Cash.Proof.cLeaf ℝ q8 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q33 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
   let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
   have q35 := @Cash.Proof.both ℝ _ q23 q17 q33 q34 Cash.Proof.z Cash.Proof.z Cash.Proof.z q31 q32 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q36 := Cash.Proof.both _ _ _ _ _ _ _ q30 q35 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q37 := Cash.Proof.both _ _ _ _ _ _ _ q36 q28 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   let q38 := Cash.Proof.pre q6 1 Cash.Proof.eps
   have q39 := @Cash.Proof.cLeaf ℝ q8 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q40 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q6) q39
   let q41 := Cash.Proof.leaf ⟨0, 1, 0⟩ q38
   let q42 := Cash.Proof.node q33 q34
   let q43 := Cash.Proof.leaf ⟨0, 1, 0⟩ q29
   let q44 := Cash.Proof.node q41 q42
   have q45 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q41 q42) (@Cash.Proof.aj ℝ q8 q43 q44)
   let q46 := Cash.Proof.node q43 q44
   let q47 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
   have q48 := Cash.Proof.right0 _ _ _ _ _ q45 (@Cash.Proof.aj ℝ q8 q46 q47)
   have q49 := Cash.Proof.normSub _ _ _ _ _ q40 (Cash.Proof.normNeg _ _ _ q27 q37) q48
   have q50 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q49 h
   have q51 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q29) (@Eq.refl Bool true)
   have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q38) (@Eq.refl Bool true)
   have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q20) (@Eq.refl Bool true)
   have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q12) (@Eq.refl Bool true)
   have q55 := @Cash.Proof.mulL ℝ _ q33 q34 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q23 q17 q24 q53 q54 (@Cash.Proof.aj ℝ q8 q23 q17)
   let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
   have q57 := Cash.Proof.mulL _ _ _ _ _ _ q52 q55 (@Cash.Proof.aj ℝ q8 q56 q24)
   let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
   let q59 := Cash.Proof.node q56 q24
   have q60 := Cash.Proof.mulL _ _ _ _ _ _ q51 q57 (@Cash.Proof.aj ℝ q8 q58 q59)
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q15) (@Eq.refl Bool true)
   let q62 := Cash.Proof.node q58 q59
   have q63 := Cash.Proof.mulL _ _ _ _ _ _ q60 q61 (@Cash.Proof.aj ℝ q8 q62 q16)
   let q65 := Cash.Proof.pre (glass K (v A) (u B)) 1 Cash.Proof.eps
   have q66 := @Cash.Proof.cLeaf ℝ q8 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q67 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (glass K (v A) (u B))) q66
   let q68 := Cash.Proof.pre (glass K (u A) (u B)) 1 Cash.Proof.eps
   let q69 := Cash.Proof.leaf ⟨1, 0, 0⟩ q68
   let q70 := Cash.Proof.leaf ⟨0, 1, 0⟩ q65
   have q71 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (glass K (u A) (u B))) q67 (@Cash.Proof.ajs ℝ q8 q69 q70)
   let q72 := Cash.Proof.pre (glass K (u A) (v B)) 1 Cash.Proof.eps
   have q73 := @Cash.Proof.cLeaf ℝ q8 q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q74 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (glass K (u A) (v B))) q73
   let q75 := Cash.Proof.leaf ⟨0, 1, 0⟩ q72
   have q76 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.node q70 q69) q75
   let q77 := glass K (v A) (v B)
   have q78 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q71 q74 q76) (@Cash.Proof.normAtom ℝ q8 q77) (@Cash.Proof.left0 ℝ _ q75 _ _ _ _ (@Cash.Proof.ajs ℝ _ q75 _) (@Cash.Proof.aj ℝ _ _ _))
   let q79 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q80 := Cash.Proof.preR (u B) _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q79)
   have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q80 rfl
   let q82 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q83 := Cash.Proof.preR (u B) _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q82)
   have q84 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q83 rfl
   let q85 := Cash.Proof.pre (u B) 1 q79
   let q86 := Cash.Proof.leaf ⟨1, 0, 0⟩ q85
   let q87 := Cash.Proof.pre (u B) 1 q82
   let q88 := Cash.Proof.leaf ⟨0, 1, 0⟩ q87
   have q89 := Cash.Proof.mulL _ _ _ _ _ _ q81 q84 (@Cash.Proof.aj ℝ q8 q86 q88)
   let q90 := Cash.Proof.pre (v B) 1 Cash.Proof.eps
   have q91 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q90)
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q91 rfl
   have q93 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q90)
   have q94 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q93 rfl
   let q95 := Cash.Proof.pre q3 1 q90
   let q96 := Cash.Proof.leaf ⟨0, 1, 0⟩ q95
   let q97 := Cash.Proof.pre q4 1 q90
   let q98 := Cash.Proof.leaf ⟨1, 0, 0⟩ q97
   have q99 := Cash.Proof.mulL _ _ _ _ _ _ q92 q94 (@Cash.Proof.aj ℝ q8 q96 q98)
   have q100 := Cash.Proof.mulR _ _ _ _ _ _ q89 q99 (@Cash.Proof.ajs ℝ _ _ _)
   have q101 := @Cash.Proof.cLeaf ℝ q8 q82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q102 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q4) q101
   let q103 := Cash.Proof.leaf ⟨0, 1, 0⟩ q82
   have q104 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q79) q103
   have q105 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q3) q102 q104
   have q106 := @Cash.Proof.cLeaf ℝ q8 q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q107 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (v B)) q106
   let q108 := Cash.Proof.pre (u B) 1 Cash.Proof.eps
   have q109 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q108) (Cash.Proof.leaf ⟨0, 1, 0⟩ q90)
   have q110 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (u B)) q107 q109
   let q111 := Cash.Proof.pre (log (v B)) 1 Cash.Proof.eps
   have q112 := Cash.Proof.preR (u A) _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q111)
   have q113 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q112 rfl
   have q114 := Cash.Proof.preR (v A) _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q111)
   have q115 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q114 rfl
   let q116 := Cash.Proof.pre (u A) 1 q111
   let q117 := Cash.Proof.leaf ⟨0, 1, 0⟩ q116
   let q118 := Cash.Proof.pre (v A) 1 q111
   let q119 := Cash.Proof.leaf ⟨1, 0, 0⟩ q118
   have q120 := Cash.Proof.mulR _ _ _ _ _ _ q113 q115 (@Cash.Proof.ajs ℝ q8 q117 q119)
   let q121 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q122 := Cash.Proof.preR (u A) _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q121)
   have q123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q122 rfl
   let q124 := Cash.Proof.pre (v A) 1 Cash.Proof.eps
   have q125 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q124)
   have q126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q125 rfl
   let q127 := Cash.Proof.pre (u A) 1 q121
   let q128 := Cash.Proof.leaf ⟨1, 0, 0⟩ q127
   let q129 := Cash.Proof.pre q5 1 q124
   let q130 := Cash.Proof.leaf ⟨0, 1, 0⟩ q129
   have q131 := Cash.Proof.mulR _ _ _ _ _ _ q123 q126 (@Cash.Proof.ajs ℝ q8 q128 q130)
   have q132 := Cash.Proof.mulL _ _ _ _ _ _ q120 q131 (@Cash.Proof.aj ℝ _ _ _)
   have q133 := @Cash.Proof.cLeaf ℝ q8 q111 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q134 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (log (v B))) q133
   let q135 := Cash.Proof.leaf ⟨1, 0, 0⟩ q121
   have q136 := @Cash.Proof.ajs ℝ q8 q135 (Cash.Proof.leaf ⟨0, 1, 0⟩ q111)
   have q137 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q5) q134 q136
   have q138 := @Cash.Proof.cLeaf ℝ q8 q124 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q139 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (v A)) q138
   let q140 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (u A) 1 Cash.Proof.eps)
   have q141 := @Cash.Proof.aj ℝ q8 q140 (Cash.Proof.leaf ⟨0, 1, 0⟩ q124)
   have q142 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (u A)) q139 q141
   have q143 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q105 q110 q100) (Cash.Proof.normMul _ _ _ _ _ q137 q142 q132) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q144 := Cash.Proof.normSub _ _ _ _ _ q143 q40 (@Cash.Proof.left0 ℝ _ _ _ q41 _ _ (@Cash.Proof.ajs ℝ _ _ q41) (@Cash.Proof.aj ℝ _ _ _))
   have q145 := @Cash.Proof.cLeaf ℝ q8 q118 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q146 := @Cash.Proof.cLeaf ℝ q8 q116 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q147 := Cash.Proof.leaf ⟨0, 1, 0⟩ q118
   let q148 := Cash.Proof.leaf ⟨1, 0, 0⟩ q116
   have q149 := @Cash.Proof.both ℝ _ q119 q117 q147 q148 Cash.Proof.z Cash.Proof.z Cash.Proof.z q145 q146 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q150 := @Cash.Proof.cLeaf ℝ q8 q129 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q151 := @Cash.Proof.cLeaf ℝ q8 q127 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q152 := Cash.Proof.leaf ⟨1, 0, 0⟩ q129
   let q153 := Cash.Proof.leaf ⟨0, 1, 0⟩ q127
   have q154 := @Cash.Proof.both ℝ _ q130 q128 q152 q153 Cash.Proof.z Cash.Proof.z Cash.Proof.z q150 q151 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q155 := Cash.Proof.both _ _ _ _ _ _ _ q149 q154 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q156 := @Cash.Proof.cLeaf ℝ q8 q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q157 := @Cash.Proof.cLeaf ℝ q8 q87 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q158 := Cash.Proof.leaf ⟨0, 1, 0⟩ q85
   let q159 := Cash.Proof.leaf ⟨1, 0, 0⟩ q87
   have q160 := @Cash.Proof.both ℝ _ q86 q88 q158 q159 Cash.Proof.z Cash.Proof.z Cash.Proof.z q156 q157 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q161 := Cash.Proof.both _ _ _ _ _ _ _ q155 q160 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q162 := @Cash.Proof.cLeaf ℝ q8 q38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q163 := @Cash.Proof.cLeaf ℝ q8 q95 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q164 := @Cash.Proof.cLeaf ℝ q8 q97 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q165 := Cash.Proof.leaf ⟨1, 0, 0⟩ q95
   let q166 := Cash.Proof.leaf ⟨0, 1, 0⟩ q97
   have q167 := @Cash.Proof.both ℝ _ q96 q98 q165 q166 Cash.Proof.z Cash.Proof.z Cash.Proof.z q163 q164 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q168 := Cash.Proof.both _ _ _ _ _ _ _ q162 q167 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q169 := Cash.Proof.both _ _ _ _ _ _ _ q168 q161 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   let q170 := Cash.Proof.node q70 q147
   have q171 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q70 q147) (@Cash.Proof.aj ℝ q8 q170 q148)
   let q172 := Cash.Proof.node q170 q148
   let q173 := Cash.Proof.node q152 q153
   have q174 := Cash.Proof.right0 _ _ _ _ _ q171 (@Cash.Proof.aj ℝ q8 q172 q173)
   let q175 := Cash.Proof.node q158 q159
   let q176 := Cash.Proof.node q172 q173
   let q177 := Cash.Proof.node q175 q69
   have q178 := Cash.Proof.both _ _ _ _ _ _ _ q174 (@Cash.Proof.ajs ℝ q8 q69 q175) (@Cash.Proof.aj ℝ q8 q176 q177)
   let q179 := Cash.Proof.node q165 q166
   let q180 := Cash.Proof.node q56 q179
   let q181 := Cash.Proof.pre q77 1 Cash.Proof.eps
   let q182 := Cash.Proof.leaf ⟨1, 0, 0⟩ q181
   let q183 := Cash.Proof.node q180 q75
   have q184 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q75 q180) (@Cash.Proof.aj ℝ q8 q182 q183)
   have q185 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q182 q183) (Cash.Proof.node q176 q177)
   have q186 := Cash.Proof.normSub _ _ _ _ _ q78 (Cash.Proof.normNeg _ _ _ q144 q169) (Cash.Proof.both _ _ _ _ _ _ _ q184 q178 q185)
   let q187 := offsetTerm K
   have q188 := @Cash.Proof.cLeaf ℝ q8 q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q189 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q3) q188
   let q190 := Cash.Proof.leaf ⟨0, 1, 0⟩ q79
   have q191 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q5) q189 (@Cash.Proof.aj ℝ q8 q135 q190)
   let q192 := Cash.Proof.pre q187 1 Cash.Proof.eps
   have q193 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.node q135 q190) (Cash.Proof.leaf ⟨1, 0, 0⟩ q192)
   have q194 := Cash.Proof.normAdd _ _ _ _ _ q191 (@Cash.Proof.normAtom ℝ q8 q187) q193
   have q195 := Cash.Proof.preL (u B) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q192)
   have q196 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q195 rfl
   have q197 := Cash.Proof.preL (u A) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q192)
   have q198 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q197 rfl
   let q199 := Cash.Proof.pre (u B) 1 q192
   let q200 := Cash.Proof.leaf ⟨0, 1, 0⟩ q199
   let q201 := Cash.Proof.pre (u A) 1 q192
   let q202 := Cash.Proof.leaf ⟨1, 0, 0⟩ q201
   have q203 := Cash.Proof.mulL _ _ _ _ _ _ q196 q198 (@Cash.Proof.ajs ℝ q8 q200 q202)
   have q204 := Cash.Proof.preL (u B) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q79)
   have q205 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q204 rfl
   have q206 := Cash.Proof.preL (u B) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q121)
   have q207 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q206 rfl
   let q208 := Cash.Proof.pre (u B) 1 q121
   let q209 := Cash.Proof.leaf ⟨0, 1, 0⟩ q208
   have q210 := Cash.Proof.mulR _ _ _ _ _ _ q207 q205 (@Cash.Proof.aj ℝ q8 q209 q86)
   have q211 := Cash.Proof.preL (u A) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q121)
   have q212 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q211 rfl
   have q213 := Cash.Proof.preL (u A) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q79)
   have q214 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q213 rfl
   let q215 := Cash.Proof.pre (u A) 1 q79
   let q216 := Cash.Proof.leaf ⟨0, 1, 0⟩ q215
   have q217 := Cash.Proof.mulR _ _ _ _ _ _ q212 q214 (@Cash.Proof.ajs ℝ q8 q128 q216)
   have q218 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.node q209 q86) (Cash.Proof.node q216 q128)
   have q219 := Cash.Proof.mulR _ _ _ _ _ _ q203 (Cash.Proof.mulL _ _ _ _ _ _ q210 q217 q218) (@Cash.Proof.aj ℝ _ _ _)
   have q220 := @Cash.Proof.cLeaf ℝ q8 q108 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q221 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (u B)) q220
   have q222 := @Cash.Proof.ajs ℝ q8 q140 (Cash.Proof.leaf ⟨0, 1, 0⟩ q108)
   have q223 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (u A)) q221 q222
   have q224 := @Cash.Proof.cLeaf ℝ q8 q201 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q225 := @Cash.Proof.cLeaf ℝ q8 q199 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q226 := Cash.Proof.leaf ⟨0, 1, 0⟩ q201
   let q227 := Cash.Proof.leaf ⟨1, 0, 0⟩ q199
   have q228 := @Cash.Proof.both ℝ _ q202 q200 q226 q227 Cash.Proof.z Cash.Proof.z Cash.Proof.z q224 q225 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q229 := @Cash.Proof.cLeaf ℝ q8 q215 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q230 := Cash.Proof.leaf ⟨1, 0, 0⟩ q215
   have q231 := @Cash.Proof.both ℝ _ q216 q128 q230 q153 Cash.Proof.z Cash.Proof.z Cash.Proof.z q229 q151 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q232 := @Cash.Proof.cLeaf ℝ q8 q208 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q233 := Cash.Proof.leaf ⟨1, 0, 0⟩ q208
   have q234 := @Cash.Proof.both ℝ _ q209 q86 q233 q158 Cash.Proof.z Cash.Proof.z Cash.Proof.z q232 q156 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q235 := Cash.Proof.both _ _ _ _ _ _ _ q231 q234 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q236 := Cash.Proof.both _ _ _ _ _ _ _ q228 q235 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q237 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normMul _ _ _ _ _ q223 q194 q219) q236
   have q238 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (glass K (u A) (u B))) q237 (@Cash.Proof.right1 ℝ _ _ _ q69 _ _ (@Cash.Proof.right1 ℝ _ _ _ q69 _ _ (@Cash.Proof.ajs ℝ _ q69 _) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ _ _))
   have q239 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q240 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q241 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q8 2) q240
   have q242 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (d K) 1 Cash.Proof.eps)
   have q243 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q242 rfl
   have q244 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (d K)) q241 q243
   have q245 := Eq.trans (@Cash.Rules.div_rule ℝ q8 (d K) 2) q244
   have q246 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (Cash.Proof.preR (u A) _ _ _ 1 q242) rfl
   have q247 := Cash.Proof.normMul _ _ _ _ _ q245 (@Cash.Proof.normAtom ℝ q8 (u A)) q246
   let q248 := arch (k K) 0
   have q249 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre q248 1 Cash.Proof.eps)
   have q250 := Cash.Proof.preL (u A) _ _ _ 1 (Cash.Proof.preL (d K) _ _ _ 1 q249)
   have q251 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q250 (@Eq.refl Bool true)
   have q252 := Cash.Proof.normMul _ _ _ _ _ q247 (@Cash.Proof.normAtom ℝ q8 q248) q251
   let q253 := Cash.Proof.pre (u A) 1 (Cash.Proof.pre (d K) 1 (Cash.Proof.pre q248 1 Cash.Proof.eps))
   have q254 := @Cash.Proof.cLeaf ℝ q8 q253 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q255 := Cash.Proof.normSub _ _ _ _ _ q238 (Cash.Proof.normNeg _ _ _ q252 q254) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q226 q227 _ _ _ (@Cash.Proof.aj ℝ _ q227 _) (@Cash.Proof.aj ℝ _ q226 _))
     (@Cash.Proof.aj ℝ _ _ _))
   have q256 := Cash.Proof.normSub _ _ _ _ _ q255 (Cash.Proof.normNeg _ _ _ q10 q28) (@Cash.Proof.left1 ℝ _ _ _ q47 _ _ (@Cash.Proof.left0 ℝ _ _ _ q47 _ _ (@Cash.Proof.aj ℝ _ _ q47) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   let q257 := wakes K (through t \ q9) (u A) 0
   let q258 := Cash.Proof.pre q257 1 Cash.Proof.eps
   have q259 := @Cash.Proof.cLeaf ℝ q8 q258 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q260 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q257) q259
   let q261 := Cash.Proof.leaf ⟨0, 1, 1⟩ q253
   let q262 := Cash.Proof.node q227 q261
   let q263 := Cash.Proof.leaf ⟨0, 1, 0⟩ q258
   let q264 := Cash.Proof.node q263 q262
   have q265 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q262 q263) (@Cash.Proof.aj ℝ q8 q226 q264)
   let q266 := Cash.Proof.node q230 q153
   let q267 := Cash.Proof.node q266 q47
   let q268 := Cash.Proof.node q233 q158
   have q269 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q226 q264) (Cash.Proof.node q267 (Cash.Proof.node q268 q69))
   have q270 := Cash.Proof.normSub _ _ _ _ _ q256 q260 (Cash.Proof.left0 _ _ _ _ _ q265 q269)
   have q271 := Cash.Proof.preR q187 _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q124)
   have q272 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q271 rfl
   let q273 := Cash.Proof.pre q187 1 q124
   let q274 := Cash.Proof.leaf ⟨1, 0, 0⟩ q273
   have q275 := Cash.Proof.mulL _ _ _ _ _ _ q196 q272 (@Cash.Proof.ajs ℝ q8 q200 q274)
   have q276 := Cash.Proof.preL (u B) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q82)
   have q277 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q276 rfl
   let q278 := Cash.Proof.node q209 q159
   have q279 := @Cash.Proof.mulR ℝ _ q135 q103 (Cash.Proof.leaf ⟨0, 1, 0⟩ q108) q209 q159 q278 q207 q277 (@Cash.Proof.aj ℝ q8 q209 q159)
   have q280 := Cash.Proof.preR q5 _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q124)
   have q281 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q280 rfl
   have q282 := Cash.Proof.preL (v A) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q82)
   have q283 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q282 rfl
   let q284 := Cash.Proof.pre (v A) 1 q82
   let q285 := Cash.Proof.leaf ⟨0, 1, 0⟩ q284
   have q286 := Cash.Proof.mulR _ _ _ _ _ _ q281 q283 (@Cash.Proof.aj ℝ q8 q152 q285)
   let q287 := Cash.Proof.node q152 q285
   have q288 := Cash.Proof.mulL _ _ _ _ _ _ q279 q286 (@Cash.Proof.ajs ℝ q8 q278 q287)
   have q289 := Cash.Proof.mulR _ _ _ _ _ _ q275 q288 (@Cash.Proof.aj ℝ _ _ _)
   have q290 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (v A)) q221 (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAdd ℝ _ _ q187 _ _ _ (@Cash.Proof.normSub ℝ _ q5 q4 q135 q103 _
     (@Cash.Proof.normAtom ℝ q8 q5) q102 (@Cash.Proof.aj ℝ _ q135 q103)) (@Cash.Proof.normAtom ℝ q8 q187) (@Cash.Proof.ajs ℝ _ _ _)) q289
   have q291 := @Cash.Proof.cLeaf ℝ q8 q273 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q292 := Cash.Proof.leaf ⟨0, 1, 0⟩ q273
   have q293 := @Cash.Proof.both ℝ _ q274 q200 q292 q227 Cash.Proof.z Cash.Proof.z Cash.Proof.z q291 q225 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q294 := @Cash.Proof.cLeaf ℝ q8 q87 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q295 := @Cash.Proof.both ℝ _ q209 q159 q233 q88 Cash.Proof.z Cash.Proof.z Cash.Proof.z q232 q294 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q296 := @Cash.Proof.cLeaf ℝ q8 q129 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q297 := @Cash.Proof.cLeaf ℝ q8 q284 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q298 := Cash.Proof.leaf ⟨1, 0, 0⟩ q284
   have q299 := @Cash.Proof.both ℝ _ q152 q285 q130 q298 Cash.Proof.z Cash.Proof.z Cash.Proof.z q296 q297 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q300 := Cash.Proof.both _ _ _ _ _ _ _ q299 q295 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q301 := Cash.Proof.both _ _ _ _ _ _ _ q293 q300 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q302 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (glass K (v A) (u B))) (Cash.Proof.normNeg _ _ _ q290 q301) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q303 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q124)
   have q304 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q303 rfl
   have q305 := Cash.Proof.normMul _ _ _ _ _ q245 (@Cash.Proof.normAtom ℝ q8 (v A)) q304
   have q306 := Cash.Proof.preR q248 _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q124)
   have q307 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (Cash.Proof.preL (d K) _ _ _ 1 q306) (@Eq.refl Bool true)
   have q308 := Cash.Proof.normMul _ _ _ _ _ q305 (@Cash.Proof.normAtom ℝ q8 q248) q307
   let q309 := Cash.Proof.pre (d K) 1 (Cash.Proof.pre q248 1 q124)
   have q310 := @Cash.Proof.cLeaf ℝ q8 q309 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q311 := Cash.Proof.normSub _ _ _ _ _ q302 (Cash.Proof.normNeg _ _ _ q308 q310) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q292 q227 _ _ _ (@Cash.Proof.ajs ℝ _ q227 _) (@Cash.Proof.aj ℝ _ q292 _))
     (@Cash.Proof.aj ℝ _ _ _))
   let q312 := Cash.Proof.leaf ⟨0, 1, 1⟩ q309
   let q313 := Cash.Proof.node q227 q17
   have q314 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q227 q17) (@Cash.Proof.aj ℝ q8 q312 q313)
   let q315 := Cash.Proof.node q312 q313
   have q316 := Cash.Proof.left1 _ _ _ _ _ q314 (@Cash.Proof.aj ℝ q8 q292 q315)
   let q317 := Cash.Proof.leaf ⟨1, 0, 0⟩ q65
   let q318 := Cash.Proof.node q130 q298
   let q319 := Cash.Proof.node q317 q318
   let q320 := Cash.Proof.node q233 q88
   let q321 := Cash.Proof.node q319 q320
   have q322 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q292 q315) q321
   have q323 := Cash.Proof.normSub _ _ _ _ _ q311 q14 (Cash.Proof.left0 _ _ _ _ _ q316 q322)
   let q324 := wakes K (through t \ q9) (v A) 0
   let q325 := Cash.Proof.pre q324 1 Cash.Proof.eps
   have q326 := @Cash.Proof.cLeaf ℝ q8 q325 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q327 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q324) q326
   let q328 := Cash.Proof.leaf ⟨0, 1, 0⟩ q325
   let q329 := Cash.Proof.node q292 q328
   have q330 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q292 q328) (@Cash.Proof.aj ℝ q8 q329 q315)
   have q331 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q329 q315) q321
   have q332 := Cash.Proof.normSub _ _ _ _ _ q323 q327 (Cash.Proof.left0 _ _ _ _ _ q330 q331)
   have q333 := @Cash.Proof.cLeaf ℝ q8 q273 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q334 := @Cash.Proof.cLeaf ℝ q8 q325 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q335 := Cash.Proof.leaf ⟨1, 0, 0⟩ q325
   have q336 := @Cash.Proof.both ℝ _ q292 q328 q274 q335 Cash.Proof.z Cash.Proof.z Cash.Proof.z q333 q334 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q337 := @Cash.Proof.cLeaf ℝ q8 q309 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q338 := @Cash.Proof.cLeaf ℝ q8 q199 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q339 := @Cash.Proof.both ℝ _ q227 q17 q200 q34 Cash.Proof.z Cash.Proof.z Cash.Proof.z q338 q32 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   let q340 := Cash.Proof.leaf ⟨1, 0, 1⟩ q309
   let q341 := Cash.Proof.node q200 q34
   have q342 := @Cash.Proof.both ℝ _ q312 q313 q340 q341 Cash.Proof.z Cash.Proof.z Cash.Proof.z q337 q339 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q343 := Cash.Proof.both _ _ _ _ _ _ _ q336 q342 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q344 := @Cash.Proof.cLeaf ℝ q8 q284 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q345 := @Cash.Proof.both ℝ _ q130 q298 q152 q285 Cash.Proof.z Cash.Proof.z Cash.Proof.z q150 q344 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q346 := @Cash.Proof.both ℝ _ q317 q318 q70 q287 Cash.Proof.z Cash.Proof.z Cash.Proof.z q66 q345 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q347 := @Cash.Proof.cLeaf ℝ q8 q208 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q348 := @Cash.Proof.both ℝ _ q233 q88 q209 q159 Cash.Proof.z Cash.Proof.z Cash.Proof.z q347 q157 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q349 := @Cash.Proof.both ℝ _ q319 q320 (Cash.Proof.node q70 q287) q278 Cash.Proof.z Cash.Proof.z Cash.Proof.z q346 q348 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q350 := Cash.Proof.both _ _ _ _ _ _ _ q343 q349 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q351 := @Cash.Proof.right0 ℝ _ q200 q34 q227 Cash.Proof.z q34 q338 (@Cash.Proof.azl ℝ q8 q34)
   let q352 := Cash.Proof.node q34 q261
   have q353 := @Cash.Proof.left0 ℝ _ q227 q261 q341 q34 q352 q351 (@Cash.Proof.aj ℝ q8 q34 q261)
   have q354 := Cash.Proof.right1 _ _ _ _ _ q353 (@Cash.Proof.aj ℝ q8 q340 q352)
   let q355 := Cash.Proof.node q340 q352
   have q356 := Cash.Proof.left1 _ _ _ _ _ q354 (@Cash.Proof.aj ℝ q8 q263 q355)
   let q357 := Cash.Proof.node q274 q226
   have q358 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q226 q274) (@Cash.Proof.aj ℝ q8 q357 q335)
   have q359 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q357 q335) (Cash.Proof.node q263 q355)
   have q360 := @Cash.Proof.left0 ℝ _ q233 q158 q209 Cash.Proof.z q158 q347 (@Cash.Proof.azl ℝ q8 q158)
   have q361 := @Cash.Proof.right0 ℝ _ q209 q159 q268 q158 q175 q360 (@Cash.Proof.aj ℝ q8 q158 q159)
   have q362 := @Cash.Proof.left0 ℝ _ q268 q69 q278 q175 q177 q361 (@Cash.Proof.aj ℝ q8 q175 q69)
   let q363 := Cash.Proof.node q287 q267
   have q364 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q267 q287) (@Cash.Proof.aj ℝ q8 q70 q363)
   have q365 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q70 q363) q177
   have q366 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q358 q356 q359) (Cash.Proof.both _ _ _ _ _ _ _ q364 q362 q365) (@Cash.Proof.aj ℝ _ _ _)
   have q367 := Cash.Proof.normSub _ _ _ _ _ q270 (Cash.Proof.normNeg _ _ _ q332 q350) q366
   have q368 := Cash.Proof.preL (u A) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q111)
   have q369 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q368 rfl
   let q370 := Cash.Proof.leaf ⟨1, 0, 0⟩ q111
   have q371 := @Cash.Proof.mulR ℝ _ q370 q190 q140 q148 q216 (Cash.Proof.node q148 q216) q369 q214 (@Cash.Proof.aj ℝ q8 q148 q216)
   have q372 := Cash.Proof.mulR _ _ _ _ _ _ q198 q371 (@Cash.Proof.aj ℝ _ q202 _)
   have q373 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q90)
   have q374 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q373 rfl
   have q375 := Cash.Proof.preL (v B) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q111)
   have q376 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q375 rfl
   let q377 := Cash.Proof.pre (v B) 1 q111
   let q378 := Cash.Proof.leaf ⟨0, 1, 0⟩ q377
   have q379 := Cash.Proof.mulR _ _ _ _ _ _ q376 q374 (@Cash.Proof.ajs ℝ q8 q378 q165)
   have q380 := Cash.Proof.preR q187 _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q90)
   have q381 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q380 rfl
   let q382 := Cash.Proof.pre q187 1 q90
   let q383 := Cash.Proof.leaf ⟨0, 1, 0⟩ q382
   have q384 := @Cash.Proof.ajs ℝ q8 q383 (Cash.Proof.node q165 q378)
   have q385 := Cash.Proof.mulL _ _ _ _ _ _ q372 (Cash.Proof.mulR _ _ _ _ _ _ q381 q379 q384) (@Cash.Proof.both ℝ _ q202 _ _ q383 _ _ _ (@Cash.Proof.aj ℝ _ q202 _) (@Cash.Proof.left1 ℝ _ q148 q216 q383 _ _ (@Cash.Proof.ajs ℝ _ q216 q383)
     (@Cash.Proof.aj ℝ _ q148 _)) (@Cash.Proof.aj ℝ _ _ _))
   have q386 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q140 _ _ (@Cash.Proof.normAtom ℝ q8 (u A)) q107 (@Cash.Proof.aj ℝ _ q140 _)) (@Cash.Proof.normAdd ℝ _ _ q187 _ _ _ (@Cash.Proof.normSub ℝ _ _ q3 _ q190 _
     (@Cash.Proof.normAtom ℝ q8 (log (v B))) q189 (@Cash.Proof.aj ℝ _ _ q190)) (@Cash.Proof.normAtom ℝ q8 q187) (@Cash.Proof.ajs ℝ _ _ _)) q385
   have q387 := @Cash.Proof.cLeaf ℝ q8 q95 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q388 := @Cash.Proof.cLeaf ℝ q8 q377 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q389 := Cash.Proof.leaf ⟨1, 0, 0⟩ q377
   have q390 := @Cash.Proof.both ℝ _ q165 q378 q96 q389 Cash.Proof.z Cash.Proof.z Cash.Proof.z q387 q388 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q391 := Cash.Proof.both _ _ _ _ _ _ _ q224 q390 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q392 := @Cash.Proof.cLeaf ℝ q8 q116 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q393 := @Cash.Proof.cLeaf ℝ q8 q382 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q394 := Cash.Proof.leaf ⟨1, 0, 0⟩ q382
   have q395 := @Cash.Proof.both ℝ _ q383 q216 q394 q230 Cash.Proof.z Cash.Proof.z Cash.Proof.z q393 q229 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q396 := Cash.Proof.both _ _ _ _ _ _ _ q392 q395 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q397 := Cash.Proof.both _ _ _ _ _ _ _ q391 q396 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   let q398 := Cash.Proof.leaf ⟨1, 0, 0⟩ q72
   let q399 := Cash.Proof.node q389 q398
   have q400 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q398 q389) (@Cash.Proof.aj ℝ q8 q96 q399)
   let q401 := Cash.Proof.node q96 q399
   have q402 := Cash.Proof.right1 _ _ _ _ _ q400 (@Cash.Proof.aj ℝ q8 q226 q401)
   let q403 := Cash.Proof.node q394 q230
   let q404 := Cash.Proof.node q117 q403
   have q405 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q226 q401) q404
   have q406 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (glass K (u A) (v B))) (Cash.Proof.normNeg _ _ _ q386 q397) (Cash.Proof.right0 _ _ _ _ _ q402 q405)
   let q407 := Cash.Proof.node q399 q261
   have q408 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q399 q261) (@Cash.Proof.aj ℝ q8 q96 q407)
   let q409 := Cash.Proof.node q96 q407
   have q410 := Cash.Proof.left1 _ _ _ _ _ q408 (@Cash.Proof.aj ℝ q8 q226 q409)
   have q411 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q226 q409) q404
   have q412 := Cash.Proof.normSub _ _ _ _ _ q406 (Cash.Proof.normNeg _ _ _ q252 q254) (Cash.Proof.left0 _ _ _ _ _ q410 q411)
   let q413 := Cash.Proof.node q23 q261
   have q414 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q261 q23) (@Cash.Proof.aj ℝ q8 q399 q413)
   let q415 := Cash.Proof.node q399 q413
   have q416 := Cash.Proof.left1 _ _ _ _ _ q414 (@Cash.Proof.aj ℝ q8 q96 q415)
   let q417 := Cash.Proof.node q96 q415
   have q418 := Cash.Proof.left1 _ _ _ _ _ q416 (@Cash.Proof.aj ℝ q8 q226 q417)
   have q419 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q226 q417) q404
   have q420 := Cash.Proof.normSub _ _ _ _ _ q412 q22 (Cash.Proof.left0 _ _ _ _ _ q418 q419)
   let q421 := Cash.Proof.node q263 q96
   have q422 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q96 q263) (@Cash.Proof.aj ℝ q8 q421 q415)
   let q423 := Cash.Proof.node q421 q415
   have q424 := Cash.Proof.left1 _ _ _ _ _ q422 (@Cash.Proof.aj ℝ q8 q226 q423)
   have q425 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q226 q423) q404
   have q426 := Cash.Proof.normSub _ _ _ _ _ q420 q260 (Cash.Proof.left0 _ _ _ _ _ q424 q425)
   have q427 := @Cash.Proof.cLeaf ℝ q8 q201 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q428 := @Cash.Proof.cLeaf ℝ q8 q258 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q429 := Cash.Proof.leaf ⟨1, 0, 0⟩ q258
   have q430 := @Cash.Proof.both ℝ _ q263 q96 q429 q165 Cash.Proof.z Cash.Proof.z Cash.Proof.z q428 q163 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q431 := @Cash.Proof.cLeaf ℝ q8 q377 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q432 := @Cash.Proof.both ℝ _ q389 q398 q378 q75 Cash.Proof.z Cash.Proof.z Cash.Proof.z q431 q73 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q433 := @Cash.Proof.cLeaf ℝ q8 q253 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   let q434 := Cash.Proof.leaf ⟨1, 0, 1⟩ q253
   have q435 := @Cash.Proof.both ℝ _ q23 q261 q33 q434 Cash.Proof.z Cash.Proof.z Cash.Proof.z q31 q433 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q436 := Cash.Proof.both _ _ _ _ _ _ _ q432 q435 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q437 := Cash.Proof.both _ _ _ _ _ _ _ q430 q436 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q438 := @Cash.Proof.both ℝ _ q226 q423 q202 (Cash.Proof.node (Cash.Proof.node q429 q165) (Cash.Proof.node (Cash.Proof.node q378 q75) (Cash.Proof.node q33 q434))) Cash.Proof.z Cash.Proof.z Cash.Proof.z q427 q437
     (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q439 := @Cash.Proof.cLeaf ℝ q8 q382 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q440 := @Cash.Proof.cLeaf ℝ q8 q215 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q441 := @Cash.Proof.both ℝ _ q394 q230 q383 q216 Cash.Proof.z Cash.Proof.z Cash.Proof.z q439 q440 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q442 := @Cash.Proof.both ℝ _ q117 q403 q148 (Cash.Proof.node q383 q216) Cash.Proof.z Cash.Proof.z Cash.Proof.z q146 q441 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q443 := Cash.Proof.both _ _ _ _ _ _ _ q438 q442 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q444 := @Cash.Proof.right0 ℝ _ q429 q165 q263 Cash.Proof.z q165 q428 (@Cash.Proof.azl ℝ q8 q165)
   have q445 := @Cash.Proof.both ℝ _ q34 q261 q33 q434 q42 Cash.Proof.z q42 (@Cash.Proof.ajs ℝ q8 q34 q33) q433 (@Cash.Proof.azr ℝ q8 q42)
   let q446 := Cash.Proof.node q340 q378
   have q447 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q340 q378) (@Cash.Proof.aj ℝ q8 q446 q75)
   let q448 := Cash.Proof.node q446 q75
   have q449 := Cash.Proof.both _ _ _ _ _ _ _ q447 q445 (@Cash.Proof.aj ℝ q8 q448 q42)
   let q450 := Cash.Proof.node q448 q42
   have q451 := Cash.Proof.both _ _ _ _ _ _ _ q444 q449 (@Cash.Proof.aj ℝ q8 q165 q450)
   have q452 := @Cash.Proof.left1 ℝ _ q274 q226 q202 Cash.Proof.z q274 q427 (@Cash.Proof.azr ℝ q8 q274)
   let q453 := Cash.Proof.node q274 q335
   have q454 := @Cash.Proof.left0 ℝ _ q357 q335 q202 q274 q453 q452 (@Cash.Proof.aj ℝ q8 q274 q335)
   have q455 := @Cash.Proof.aj ℝ q8 q453 (Cash.Proof.node q165 q450)
   let q456 := Cash.Proof.node q383 q285
   have q457 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q285 q383) (@Cash.Proof.aj ℝ q8 q152 q456)
   have q458 := @Cash.Proof.left0 ℝ _ q230 q153 q216 Cash.Proof.z q153 q440 (@Cash.Proof.azl ℝ q8 q153)
   let q459 := Cash.Proof.node q153 q47
   have q460 := @Cash.Proof.left0 ℝ _ q266 q47 q216 q153 q459 q458 (@Cash.Proof.aj ℝ q8 q153 q47)
   let q461 := Cash.Proof.node q152 q456
   have q462 := Cash.Proof.both _ _ _ _ _ _ _ q457 q460 (@Cash.Proof.aj ℝ q8 q461 q459)
   let q463 := Cash.Proof.node q70 q148
   let q464 := Cash.Proof.node q461 q459
   have q465 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q70 q148) q462 (@Cash.Proof.aj ℝ q8 q463 q464)
   have q466 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q463 q464) q177
   have q467 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q454 q451 q455) (Cash.Proof.left0 _ _ _ _ _ q465 q466) (@Cash.Proof.aj ℝ _ _ _)
   let q468 := d K / 2 * v A * q248
   have q469 := Cash.Proof.normSub (blemish K L j t (u A) (u B) - (glass K (v A) (u B) - (v A - u B) * (q5 - q4 + q187) - q468 - q11 - q324)) _ _ _ _ q367 (Cash.Proof.normNeg _ _ _ q426 q443) q467
   have q470 := Cash.Proof.preL (v A) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q111)
   have q471 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q470 rfl
   let q472 := Cash.Proof.node q119 q285
   have q473 := @Cash.Proof.mulR ℝ _ q370 q103 (Cash.Proof.leaf ⟨1, 0, 0⟩ q124) q119 q285 q472 q471 q283 (@Cash.Proof.aj ℝ q8 q119 q285)
   have q474 := Cash.Proof.mulR _ _ _ _ _ _ q272 q473 (@Cash.Proof.aj ℝ q8 q274 q472)
   have q475 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q90)
   have q476 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q475 rfl
   let q477 := Cash.Proof.node q98 q378
   have q478 := @Cash.Proof.mulR ℝ _ q370 q103 (Cash.Proof.leaf ⟨0, 1, 0⟩ q90) q378 q98 q477 q376 q476 (@Cash.Proof.ajs ℝ q8 q378 q98)
   have q479 := Cash.Proof.mulR _ _ _ _ _ _ q381 q478 (@Cash.Proof.ajs ℝ q8 q383 q477)
   have q480 := Cash.Proof.mulL _ _ _ _ _ _ q474 q479 (@Cash.Proof.both ℝ _ q274 q472 q477 q383 _ _ _ (@Cash.Proof.aj ℝ _ q274 q477) (@Cash.Proof.left1 ℝ _ q119 q285 q383 q456 _ (@Cash.Proof.ajs ℝ q8 q285 q383)
     (@Cash.Proof.aj ℝ _ q119 q456)) (@Cash.Proof.aj ℝ _ _ _))
   have q481 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (v A)) q107 (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.normAdd ℝ _ _ q187 _ _ _ (@Cash.Proof.normSub ℝ _ _ q4 q370 q103 _
     (@Cash.Proof.normAtom ℝ q8 (log (v B))) q102 (@Cash.Proof.aj ℝ _ q370 q103)) (@Cash.Proof.normAtom ℝ q8 q187) (@Cash.Proof.ajs ℝ _ _ _)) q480
   have q482 := Cash.Proof.normNeg _ _ _ q481 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q274 q477 q292 _ _ _ _ q291 (@Cash.Proof.both ℝ _ q98 q378 q166 q389 _ _ _ q164 q388 (@Cash.Proof.azl ℝ q8 Cash.Proof.z))
     (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.both ℝ _ q119 q456 q147 _ _ _ _ q145 (@Cash.Proof.both ℝ _ q383 q285 q394 q298 _ _ _ q393 q297 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z))
     (@Cash.Proof.azl ℝ q8 Cash.Proof.z))
   have q483 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q77) q482 (@Cash.Proof.right0 ℝ _ _ _ q182 _ _ (@Cash.Proof.right0 ℝ _ q292 _ q182 _ _ (@Cash.Proof.ajs ℝ _ q182 q292) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ _ _))
   let q484 := Cash.Proof.node q312 q389
   have q485 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q389 q312) (@Cash.Proof.aj ℝ q8 q166 q484)
   let q486 := Cash.Proof.node q292 q182
   let q487 := Cash.Proof.node q166 q484
   have q488 := Cash.Proof.left1 _ _ _ _ _ q485 (@Cash.Proof.aj ℝ q8 q486 q487)
   let q489 := Cash.Proof.node q394 q298
   let q490 := Cash.Proof.node q147 q489
   have q491 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q486 q487) q490
   have q492 := Cash.Proof.normSub _ _ _ _ _ q483 (Cash.Proof.normNeg _ _ _ q308 q310) (Cash.Proof.left0 _ _ _ _ _ q488 q491)
   have q493 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q26) q30
   let q494 := Cash.Proof.node q43 q182
   have q495 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q182 q43) (@Cash.Proof.aj ℝ q8 q292 q494)
   let q496 := Cash.Proof.node q292 q494
   have q497 := Cash.Proof.left0 _ _ _ _ _ q495 (@Cash.Proof.aj ℝ q8 q496 q487)
   have q498 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q496 q487) q490
   have q499 := Cash.Proof.normSub _ _ _ _ _ q492 q493 (Cash.Proof.left0 _ _ _ _ _ q497 q498)
   let q500 := Cash.Proof.node q328 q494
   have q501 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q494 q328) (@Cash.Proof.aj ℝ q8 q292 q500)
   let q502 := Cash.Proof.node q292 q500
   have q503 := Cash.Proof.left0 _ _ _ _ _ q501 (@Cash.Proof.aj ℝ q8 q502 q487)
   have q504 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q502 q487) q490
   have q505 := Cash.Proof.normSub _ _ _ _ _ q499 q327 (Cash.Proof.left0 _ _ _ _ _ q503 q504)
   have q506 := @Cash.Proof.right0 ℝ _ q328 q494 q335 Cash.Proof.z q494 q326 (@Cash.Proof.azl ℝ q8 q494)
   have q507 := @Cash.Proof.both ℝ _ q274 q335 q292 q500 Cash.Proof.z q494 q494 q291 q506 (@Cash.Proof.azl ℝ q8 q494)
   have q508 := Cash.Proof.both _ _ _ _ _ _ _ q310 q388 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q509 := @Cash.Proof.left0 ℝ _ q446 q75 q484 Cash.Proof.z q75 q508 (@Cash.Proof.azl ℝ q8 q75)
   let q510 := Cash.Proof.node q75 q42
   have q511 := @Cash.Proof.left0 ℝ _ q448 q42 q484 q75 q510 q509 (@Cash.Proof.aj ℝ q8 q75 q42)
   have q512 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q165 q166) q511 (@Cash.Proof.aj ℝ q8 q179 q510)
   have q513 := @Cash.Proof.aj ℝ q8 q494 (Cash.Proof.node q179 q510)
   have q514 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q70 q147) (@Cash.Proof.aj ℝ q8 q170 q148)
   have q515 := Cash.Proof.both _ _ _ _ _ _ _ q393 q297 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q516 := @Cash.Proof.left1 ℝ _ q152 q456 q489 Cash.Proof.z q152 q515 (@Cash.Proof.azr ℝ q8 q152)
   let q517 := Cash.Proof.node q152 q459
   have q518 := @Cash.Proof.left0 ℝ _ q461 q459 q489 q152 q517 q516 (@Cash.Proof.aj ℝ q8 q152 q459)
   have q519 := Cash.Proof.both _ _ _ _ _ _ _ q514 q518 (@Cash.Proof.aj ℝ q8 q172 q517)
   have q520 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q172 q517) q177
   have q521 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q507 q512 q513) (Cash.Proof.left0 _ _ _ _ _ q519 q520) (@Cash.Proof.aj ℝ _ _ _)
   let q522 := blemish K L j t (u A) (u B) - blemish K L j t (v A) (u B)
   have q523 := Cash.Proof.normAdd (q522 - (glass K (u A) (v B) - (u A - v B) * (log (v B) - q3 + q187) - d K / 2 * u A * q248 - q19 - q257)) _ _ _ _ q469 q505 q521
   have q524 := @Cash.Proof.cLeaf ℝ q8 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q525 := @Cash.Proof.cLeaf ℝ q8 q181 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q526 := @Cash.Proof.both ℝ _ q43 q182 q58 (Cash.Proof.leaf ⟨0, 1, 0⟩ q181) Cash.Proof.z Cash.Proof.z Cash.Proof.z q524 q525 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q527 := @Cash.Proof.cLeaf ℝ q8 q97 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q528 := @Cash.Proof.both ℝ _ q165 q166 q96 q98 Cash.Proof.z Cash.Proof.z Cash.Proof.z q387 q527 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q529 := @Cash.Proof.cLeaf ℝ q8 q72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q530 := Cash.Proof.both _ _ _ _ _ _ _ q21 q13 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q531 := Cash.Proof.both _ _ _ _ _ _ _ q529 q530 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q532 := @Cash.Proof.both ℝ _ q179 q510 (Cash.Proof.node q96 q98) (Cash.Proof.node q398 q24) Cash.Proof.z Cash.Proof.z Cash.Proof.z q528 q531 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q533 := Cash.Proof.both _ _ _ _ _ _ _ q526 q532 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q534 := @Cash.Proof.cLeaf ℝ q8 q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q535 := @Cash.Proof.cLeaf ℝ q8 q118 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q536 := @Cash.Proof.both ℝ _ q70 q147 q317 q119 Cash.Proof.z Cash.Proof.z Cash.Proof.z q534 q535 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   let q537 := Cash.Proof.node q317 q119
   have q538 := @Cash.Proof.both ℝ _ q170 q148 q537 q117 Cash.Proof.z Cash.Proof.z Cash.Proof.z q536 q392 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q539 := @Cash.Proof.cLeaf ℝ q8 q127 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q540 := @Cash.Proof.cLeaf ℝ q8 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q541 := @Cash.Proof.both ℝ _ q153 q47 q128 q16 Cash.Proof.z Cash.Proof.z Cash.Proof.z q539 q540 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   let q542 := Cash.Proof.node q128 q16
   have q543 := @Cash.Proof.both ℝ _ q152 q459 q130 q542 Cash.Proof.z Cash.Proof.z Cash.Proof.z q296 q541 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q544 := Cash.Proof.both _ _ _ _ _ _ _ q538 q543 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q545 := @Cash.Proof.cLeaf ℝ q8 q85 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q546 := @Cash.Proof.both ℝ _ q158 q159 q86 q88 Cash.Proof.z Cash.Proof.z Cash.Proof.z q545 q294 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q547 := @Cash.Proof.cLeaf ℝ q8 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q548 := @Cash.Proof.both ℝ _ q175 q69 (Cash.Proof.node q86 q88) (Cash.Proof.leaf ⟨0, 1, 0⟩ q68) Cash.Proof.z Cash.Proof.z Cash.Proof.z q546 q547 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q549 := Cash.Proof.both _ _ _ _ _ _ _ q544 q548 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q550 := Cash.Proof.both _ _ _ _ _ _ _ q533 q549 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   let q551 := q522 - blemish K L j t (u A) (v B) + (q77 - (v A - v B) * (log (v B) - q4 + q187) - q468 - q26 - q324)
   have q552 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q58 _ q182 _ q58 q525 (@Cash.Proof.azr ℝ _ q58)) (@Cash.Proof.both ℝ _ q180 q75 _ _ q56 q24 q59 (@Cash.Proof.left1 ℝ _ q56 q179 _ _ q56 q528 (@Cash.Proof.azr ℝ _ q56))
     (@Cash.Proof.right0 ℝ _ q398 q24 q75 _ q24 q529 (@Cash.Proof.azl ℝ _ q24)) (@Cash.Proof.aj ℝ q8 q56 q24)) (@Cash.Proof.aj ℝ q8 q58 q59)
   have q553 := @Cash.Proof.right0 ℝ _ q128 q16 q153 Cash.Proof.z q16 q539 (@Cash.Proof.azl ℝ q8 q16)
   have q554 := @Cash.Proof.both ℝ _ q152 q153 q130 q542 Cash.Proof.z q16 q16 q296 q553 (@Cash.Proof.azl ℝ q8 q16)
   let q555 := Cash.Proof.node q537 q117
   have q556 := @Cash.Proof.both ℝ _ q172 q173 q555 (Cash.Proof.node q130 q542) Cash.Proof.z q16 q16 q538 q554 (@Cash.Proof.azl ℝ q8 q16)
   have q557 := Cash.Proof.both _ _ _ _ _ _ _ q556 q548 (@Cash.Proof.azr ℝ q8 q16)
   have q558 := Cash.Proof.both _ _ _ _ _ _ _ q552 q557 (@Cash.Proof.aj ℝ q8 q62 q16)
   have q559 := Cash.Proof.normSub q7 _ _ _ _ q186 (Cash.Proof.normNeg q551 _ _ q523 q550) q558
   have q560 := fun (q64 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q7) => Cash.Proof.certify _ _ _ _ q559 q64
   have q562 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q182 q183 _ _ _ _ _ q525 (@Cash.Proof.both ℝ _ q180 q75 _ q398 _ _ _ (@Cash.Proof.both ℝ _ q56 q179 q41 _ _ _ _ q39 q528 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) q529
     (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.both ℝ _ q176 q177 _ _ _ _ _ (@Cash.Proof.both ℝ _ q172 q173 q555 _ _ _ _ q538 (@Cash.Proof.both ℝ _ q152 q153 q130 q128 _ _ _ q296 q539
     (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) q548 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q563 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q43 q182 _ _ q43 q525 (@Cash.Proof.azr ℝ _ q43)) (@Cash.Proof.both ℝ _ q179 q510 _ q398 q41 q42 q44 (@Cash.Proof.right1 ℝ _ q41 _ q179 _ q41 q528
     (@Cash.Proof.azr ℝ _ q41)) (@Cash.Proof.left0 ℝ _ q75 q42 q398 _ q42 q529 (@Cash.Proof.azl ℝ _ q42)) (@Cash.Proof.aj ℝ q8 q41 q42)) (@Cash.Proof.aj ℝ q8 q43 q44)
   have q564 := @Cash.Proof.left0 ℝ _ q153 q47 q128 Cash.Proof.z q47 q539 (@Cash.Proof.azl ℝ q8 q47)
   have q565 := @Cash.Proof.both ℝ _ q152 q459 q130 q128 Cash.Proof.z q47 q47 q296 q564 (@Cash.Proof.azl ℝ q8 q47)
   have q566 := @Cash.Proof.both ℝ _ q172 q517 q555 (Cash.Proof.node q130 q128) Cash.Proof.z q47 q47 q538 q565 (@Cash.Proof.azl ℝ q8 q47)
   have q567 := Cash.Proof.both _ _ _ _ _ _ _ q566 q548 (@Cash.Proof.azr ℝ q8 q47)
   have q568 := Cash.Proof.both _ _ _ _ _ _ _ q563 q567 (@Cash.Proof.aj ℝ q8 q46 q47)
   have q569 := Cash.Proof.normSub q551 _ _ _ _ q523 (Cash.Proof.normNeg q7 _ _ q186 q562) q568
   have q570 := fun (q561 : Cash.Proof.cmp Cash.Proof.Kind.gt q7 q2) => Cash.Proof.certify _ _ _ _ q569 q561
   have q572 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q29) rfl
   have q573 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q38) rfl
   have q574 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q20) rfl
   have q575 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q12) rfl
   have q576 := @Cash.Proof.mulL ℝ _ q23 q17 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q33 q34 q42 q574 q575 (@Cash.Proof.aj ℝ q8 q33 q34)
   have q577 := @Cash.Proof.mulL ℝ _ q56 q24 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q41 q42 q44 q573 q576 (@Cash.Proof.aj ℝ q8 q41 q42)
   have q578 := @Cash.Proof.mulL ℝ _ q58 q59 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q43 q44 q46 q572 q577 (@Cash.Proof.aj ℝ q8 q43 q44)
   have q579 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q15) rfl
   have q580 := @Cash.Proof.mulL ℝ _ q62 q16 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q46 q47 (Cash.Proof.node q46 q47) q578 q579 (@Cash.Proof.aj ℝ q8 q46 q47)
   have q581 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q50 q63) q580
   have q582 := Cash.Proof.both _ _ _ _ _ _ _ q39 q35 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q583 := Cash.Proof.both _ _ _ _ _ _ _ q30 q582 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q584 := Cash.Proof.both _ _ _ _ _ _ _ q583 q28 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q586 := fun (q571 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q62 q16)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q571 q581 q584)
   have q589 := fun (q1 : ¬q2 = q7) => have q587 := (Or.resolve_left (Or.imp q560 q570 (Cash.Proof.neCases _ _ _ q1)) q586 :); have q588 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q50 q63) q587 q584 :);
     (Cash.Proof.hfalse q588 :)
   exact Classical.byContradiction q589)

omit [IsGalois ℚ K] in
lemma arch_cost :
    ∃ C : ℝ, 0 < C ∧ ∀ {t x y : ℝ}, 0 < y → y ≤ x → exp (-t) ≤ y/x →
      |x*(arch (k K) (y/x)-arch (k K) 0)| ≤ C * y * (1+t) := by
  obtain ⟨C,hc,h⟩ := arch_small (k := k K) (by (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1 qi2
                                                let q3 : (Cash.Proof.Setup ℚ) := { f := Rat.instField, o := Rat.linearOrder, h := Rat.instIsStrictOrderedRing }
                                                let q5 : ℚ := Cash.Proof.pre (Nat.cast (k K)) 1 Cash.Proof.eps
                                                have q6 := @Cash.Proof.cLeaf ℚ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℚ q3 (Nat.cast (k K))) q6
                                                have q8 := @Cash.Proof.aj ℚ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                                have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℚ q3 1) q7 q8
                                                have q10 := fun (q2 : k K = 1) => have q4 := (@Cash.Proof.sendCmp ℚ q3 ℕ (Cash.embeddingNat ℚ) Cash.Proof.Kind.eq (k K) 1 q2 :); (Cash.Proof.certify _ _ _ _ q9 q4 :)
                                                have q14 := fun (q11 : k K = 2) => have q12 := (@Cash.Proof.sendCmp ℚ q3 ℕ (Cash.embeddingNat ℚ) Cash.Proof.Kind.eq (k K) 2 q11 :);
                                                  (Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℚ _ _ _ _ _ _ (@Cash.Proof.normNat ℚ _ 2) q7 (@Cash.Proof.aj ℚ _ _ _)) q12 :)
                                                have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℚ q3 Cash.Proof.eps) rfl
                                                have q17 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℚ q3 q5) rfl
                                                have q18 := Cash.Proof.mulL _ _ _ _ _ _ q16 q17 (@Cash.Proof.aj ℚ _ _ _)
                                                have q20 := @Cash.Proof.cLeaf ℚ q3 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℚ q3 Cash.Proof.eps) rfl
                                                have q27 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℚ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℚ q3 (⟨2, 0, 0⟩) rfl) q26
                                                have q28 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℚ q3 Cash.Proof.eps) rfl
                                                have q29 := Cash.Proof.mulL _ _ _ _ _ _ q28 q17 (@Cash.Proof.aj ℚ _ _ _)
                                                have q30 := @Cash.Proof.cLeaf ℚ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                have q31 := @Cash.Proof.azl ℚ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                                                have q36 := fun (q1 : ¬0 < k K) => have q21 := (@Cash.Proof.sendCmp ℚ q3 ℕ (Cash.embeddingNat ℚ) Cash.Proof.Kind.ge (k K) 0 (Cash.Proof.negLT _ _ _ q1) :);
                                                  have q22 := (Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℚ _ _ _ _ _ _ (@Cash.Proof.normNatZero ℚ _) q7 (@Cash.Proof.azl ℚ _ _)) q21 :); have q24 := (fun
                                                  (q15 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5))) => have q19 := (Cash.Proof.hadd _ _ _ _ _
                                                  (@Cash.Proof.hpos ℚ q3 (⟨1, 0, 0⟩) rfl) (Cash.Proof.heqMul _ _ _ q15 q18) (@Cash.Proof.right0 ℚ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℚ _ _ _ _ rfl) (@Cash.Proof.azl ℚ _ _)) :);
                                                  have q23 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q22 q19 q20 :); (Cash.Proof.hfalse q23 :) :); have q34 := (fun (q25 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node
                                                  (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5))) => have q32 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q27 (Cash.Proof.heqMul _ _ _ q25 q29)
                                                  (Cash.Proof.right0 _ _ _ _ _ q30 q31) :); have q33 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q22 q32 q20 :); (Cash.Proof.hfalse q33 :) :);
                                                  (Or.elim (Or.imp q10 q14 (@k_cases _ _ qi2)) q24 q34 :)
                                                exact Classical.byContradiction q36))
  refine ⟨C,hc,?_⟩
  intro t x y hy le lo
  have hx := hy.trans_le le
  have hp := div_pos hy hx
  have h1 := (div_le_one hx).mpr le
  have lg : |log (y/x)| ≤ t := by (set_option backward.isDefEq.respectTransparency false in
                                   let q2 := log (y / x)
                                   let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                   have q5 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre |q2| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|q2|)) q5
                                   let q7 := Cash.Proof.pre (log (y / x)) 1 Cash.Proof.eps
                                   let q8 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |q2| 1 Cash.Proof.eps)
                                   have q9 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) q8
                                   have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (y / x))) q6 q9
                                   have q12 := fun (q3 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q10 q3
                                   have q14 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (y / x))) q14
                                   have q16 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) q8
                                   have q18 := fun (q13 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q15 q6 q16) q13
                                   have q19 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 q2))
                                   have q21 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 t) q21
                                   have q23 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (y / x))) (Cash.Proof.normNeg _ _ _ q22 q23) (@Cash.Proof.aj ℝ _ _ _)
                                   have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 (Iff.mpr (@le_log_iff_exp_le (-t) _ hp) lo)
                                   have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
                                   have q27 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre t 1 Cash.Proof.eps)
                                   have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q27 rfl
                                   have q29 := Cash.Proof.mulL _ _ _ _ _ _ q26 q28 (@Cash.Proof.aj ℝ _ _ _)
                                   have q30 := Cash.Proof.hmul _ _ _ _ _ q25 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q29
                                   have q32 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre |q2| 1 Cash.Proof.eps)
                                   have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q32 rfl
                                   have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q27 rfl
                                   have q35 := Cash.Proof.mulL _ _ _ _ _ _ q33 q34 (@Cash.Proof.aj ℝ _ _ _)
                                   have q38 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q32 rfl
                                   have q39 := Cash.Proof.mulL _ _ _ _ _ _ q26 q38 (@Cash.Proof.aj ℝ _ _ _)
                                   have q40 := @Cash.Proof.aLeaf ℝ q4 q7 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                                   have q41 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre |q2| 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                   have q42 := Cash.Proof.both _ _ _ _ _ _ _ q40 q41 (@Cash.Proof.azr ℝ _ _)
                                   have q44 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q45 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normZero ℝ _) q15 (@Cash.Proof.azl ℝ _ _)) (log_nonpos (LT.lt.le hp) h1)
                                   have q52 := fun (q1 : ¬|q2| ≤ t) => have q31 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ t _ _ _ (@Cash.Proof.normAtom ℝ q4 (|q2|)) q22 (@Cash.Proof.aj ℝ _ _ _))
                                     (Cash.Proof.negLE _ _ _ q1) :); have q36 := (Cash.Proof.hmul _ _ _ _ _ q31 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q35 :); have q37 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q30 q36
                                     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) :); have q47 := (fun (q20 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node
                                     (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) q8)) => have q43 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q37 (Cash.Proof.heqMul _ _ _ q20 q39) q42 :);
                                     have q46 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q45 q43 q44 :); (Cash.Proof.hfalse q46 :) :); have q51 := (fun (q48 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf
                                     ⟨0, 1, 0⟩ q7) q8)) => have q49 := (Cash.Proof.hadd _ _ _ _ _ q31 q48 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ q8 _ _ _ q5 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                     have q50 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q25 q49 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q14 q21 (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q50 :) :);
                                     (Or.elim (Or.imp q12 q18 (And.right q19)) q47 q51 :)
                                   exact Classical.byContradiction q52)

  rw [abs_mul,abs_of_pos hx]
  apply (mul_le_mul_of_nonneg_left (h _ ⟨hp.le,h1⟩) hx.le).trans
  rw [← mul_assoc,mul_left_comm x, mul_div_cancel₀ _ hx.ne']
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q3 := Cash.Proof.pre |log (y / x)| 1 Cash.Proof.eps
   have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (|log (y / x)|)) q4
   have q6 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
   have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q5 q6
   have q8 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q7 lg
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q10 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 Cash.Proof.eps))
   have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 C) q9 q10
   have q12 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 hc
   have q13 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
   have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 y) q9 q13
   have q15 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q14 hy
   have q16 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre y 1 Cash.Proof.eps)
   have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q16) rfl
   have q18 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre t 1 Cash.Proof.eps)
   have q19 := Cash.Proof.preR C _ _ _ 1 (Cash.Proof.preR y _ _ _ 1 q18)
   have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
   have q21 := Cash.Proof.preR y _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q3)
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR C _ _ _ 1 q21) (@Eq.refl Bool true)
   have q23 := Cash.Proof.mulL _ _ _ _ _ _ q20 q22 (@Cash.Proof.ajs ℝ _ _ _)
   have q24 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q8 (Cash.Proof.hmul _ _ _ _ _ q12 q15 q17) q23
   have q25 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre C 1 (Cash.Proof.pre y 1 Cash.Proof.eps))
   have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
   have q27 := Cash.Proof.preL y _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q3)
   have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q27) (@Eq.refl Bool true)
   have q29 := Cash.Proof.mulR _ _ _ _ _ _ q26 q28 (@Cash.Proof.ajs ℝ _ _ _)
   have q30 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normMul ℝ _ C y _ _ _ (@Cash.Proof.normAtom ℝ q2 C) (@Cash.Proof.normAtom ℝ q2 y) q17) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normAtom ℝ q2 (|log
     (y / x)|)) (@Cash.Proof.aj ℝ _ _ _)) q29
   have q31 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre t 1 Cash.Proof.eps)
   have q32 := Cash.Proof.preL C _ _ _ 1 (Cash.Proof.preL y _ _ _ 1 q31)
   have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
   have q34 := Cash.Proof.mulR _ _ _ _ _ _ q26 q33 (@Cash.Proof.ajs ℝ _ _ _)
   have q35 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normMul ℝ _ C y _ _ _ (@Cash.Proof.normAtom ℝ q2 C) (@Cash.Proof.normAtom ℝ q2 y) q17) (@Cash.Proof.normAdd ℝ _ _ t _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normAtom ℝ q2 t)
     (@Cash.Proof.aj ℝ _ _ _)) q34
   have q36 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre C 1 (Cash.Proof.pre y 1 (Cash.Proof.pre t 1 Cash.Proof.eps))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q37 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre C 1 (Cash.Proof.pre y 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q38 := Cash.Proof.both _ _ _ _ _ _ _ q36 q37 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q39 := Cash.Proof.normSub _ _ _ _ _ q30 (Cash.Proof.normNeg _ _ _ q35 q38) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q37 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q42 := fun (q1 : ¬C * y * (1 + |log (y / x)|) ≤ C * y * (1 + t)) => have q40 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q39 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q41 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q24 q40
     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q36 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q41 :)
   exact Classical.byContradiction q42)

lemma blemish_cost :
    ∃ C : ℝ, 0 < C ∧ ∀ {j t x y : ℝ}, 0 ≤ t → t ≤ 2*j →
      0 < y → y ≤ x → exp (-t) ≤ y/x →
      |blemish K L j t x y| ≤ C * y * (1+t) := by
  obtain ⟨A,ha,a⟩ := arch_cost K
  obtain ⟨B,hb,b⟩ := bill_clean K L
  have dpos := d_pos K
  refine ⟨d K / 2 * A + B, by (set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1 qi2 _ _ _
                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                               let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                               have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                               have q5 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps))
                               have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 B) q4 q5
                               have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 hb
                               have q8 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                               have q9 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q8
                               have q10 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (d K) 1 Cash.Proof.eps)
                               have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q10 rfl
                               have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (d K)) q9 q11
                               have q13 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre A 1 Cash.Proof.eps)
                               have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (Cash.Proof.preL (d K) _ _ _ 1 q13) rfl
                               have q15 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 (d K) 2) q12) (@Cash.Proof.normAtom ℝ q3 A) q14
                               have q16 := Cash.Proof.normAdd _ _ _ _ _ q15 (@Cash.Proof.normAtom ℝ q3 B) (@Cash.Proof.ajs ℝ _ _ _)
                               have q17 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre B 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q18 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (d K) 1 (Cash.Proof.pre A 1 Cash.Proof.eps)) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                               have q19 := Cash.Proof.both _ _ _ _ _ _ _ q17 q18 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                               have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q16 q19) (@Cash.Proof.azl ℝ _ _)
                               have q22 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d K) 1 Cash.Proof.eps))
                               have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (d K)) q4 q22
                               have q24 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q23 dpos
                               have q25 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre A 1 Cash.Proof.eps))
                               have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 A) q4 q25
                               have q27 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q26 ha
                               have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d K) _ _ _ 1 q13) rfl
                               have q29 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (d K) 1 (Cash.Proof.pre A 1 Cash.Proof.eps))
                               have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q29 rfl
                               have q31 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q24 q27 q28) (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q30
                               have q34 := fun (q1 : ¬0 < d K / 2 * A + B) => have q21 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q20 (@Cash.Proof.negLT ℝ _ _ _ q1) :); have q32 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q21 q31
                                 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) :); have q33 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q32 q17 :); (Cash.Proof.hfalse q33 :)
                               exact Classical.byContradiction q34), ?_⟩
  intro j t x y ht tj hy le lo
  set S := through t \ (clean L j).rect
  have hbill : bill K S ≤ B * t := b ht tj
  rw [blemish,glass_explicit K hy le,wakes_rect K (clean L j).rect (hy.trans_le le) lo]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 _
   let q2 := (x - y) * (log y - log x + offsetTerm K)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 := arch (k K) (y / x)
   let q5 := Cut.rect (clean L j)
   let q6 := wakes K q5 x y
   let q7 := through t \ q5
   let q8 := wakes K q7 x y
   let q9 := arch (k K) 0
   let q10 := wakes K q7 x 0
   let q11 := q2 + d K / 2 * x * q4 + (q6 + q8) - q2 - d K / 2 * x * q9 - q6 - q10
   let q12 := |q11|
   let q13 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q14 := Cash.Proof.pre q10 1 Cash.Proof.eps
   have q15 := @Cash.Proof.cLeaf ℝ q13 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q13 q10) q15
   let q17 := Cash.Proof.pre q8 1 Cash.Proof.eps
   let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
   let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
   have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q13 q8) q16 (@Cash.Proof.ajs ℝ q13 q18 q19)
   have q21 := @Cash.Proof.cLeaf ℝ q13 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q22 := @Cash.Proof.cLeaf ℝ q13 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
   let q24 := Cash.Proof.leaf ⟨0, 1, 0⟩ q17
   have q25 := @Cash.Proof.both ℝ _ q19 q18 q23 q24 Cash.Proof.z Cash.Proof.z Cash.Proof.z q21 q22 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   let q26 := wakes K S x y - wakes K S x 0
   let q27 := |q26|
   let q28 := Cash.Proof.pre q27 1 Cash.Proof.eps
   let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
   have q30 := @Cash.Proof.ajs ℝ q13 q29 (Cash.Proof.node q23 q24)
   have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q13 q27) (@Cash.Proof.normNeg _ q13 _ _ _ q20 q25) q30
   have q32 := @And.right (0 ≤ |q26|) (q26 ≤ |q26| ∧ -q26 ≤ |q26| ∧ (|q26| = q26 ∨ |q26| = -q26)) (@Cash.Rules.abs_rule ℝ q13 q26)
   have q33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q31 (And.left q32)
   have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q13) (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   let q35 := Cash.Proof.pre y 1 Cash.Proof.eps
   have q36 := @Cash.Proof.azr ℝ q13 (Cash.Proof.leaf ⟨1, 0, 0⟩ q35)
   have q37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q13 y) q34 q36
   have q38 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q37 hy
   let q39 := Cash.Proof.pre t 1 Cash.Proof.eps
   have q40 := Cash.Proof.preL B _ _ _ 1 (@Cash.Proof.epsL ℝ q13 q39)
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
   have q42 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q13 B) (@Cash.Proof.normAtom ℝ q13 t) q41
   let q43 := bill K q7
   let q44 := Cash.Proof.pre q43 1 Cash.Proof.eps
   have q45 := @Cash.Proof.cLeaf ℝ q13 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q46 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q13 q43) q45
   have q47 := @Cash.Proof.ajs ℝ q13 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 q39)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q44)
   have q48 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q42 q46 q47) hbill
   have q49 := Cash.Proof.preL y _ _ _ 1 (@Cash.Proof.epsL ℝ q13 q39)
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR B _ _ _ 1 q49) rfl
   have q51 := @Cash.Proof.preL ℝ _ y Cash.Proof.eps q44 q44 1 (@Cash.Proof.epsL ℝ q13 q44)
   have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q51 (@Eq.refl Bool true)
   let q53 := Cash.Proof.pre y 1 q44
   let q54 := Cash.Proof.leaf ⟨0, 1, 0⟩ q53
   let q55 := Cash.Proof.pre B 1 (Cash.Proof.pre y 1 q39)
   let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
   have q57 := Cash.Proof.mulR _ _ _ _ _ _ q52 q50 (@Cash.Proof.aj ℝ q13 q54 q56)
   have q58 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q13 Cash.Proof.eps) rfl
   have q59 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q13 2) q58
   have q60 := @Cash.Proof.epsR ℝ q13 (Cash.Proof.pre (d K) 1 Cash.Proof.eps)
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q60 rfl
   have q62 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q13 (d K)) q59 q61
   have q63 := Eq.trans (@Cash.Rules.div_rule ℝ q13 (d K) 2) q62
   have q64 := @Cash.Proof.epsL ℝ q13 (Cash.Proof.pre A 1 Cash.Proof.eps)
   have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (Cash.Proof.preL (d K) _ _ _ 1 q64) rfl
   have q66 := Cash.Proof.normMul _ _ _ _ _ q63 (@Cash.Proof.normAtom ℝ q13 A) q65
   have q67 := Cash.Proof.normAdd _ _ _ _ _ q66 (@Cash.Proof.normAtom ℝ q13 B) (@Cash.Proof.ajs ℝ _ _ _)
   have q68 := Cash.Proof.preL B _ _ _ 1 (@Cash.Proof.epsL ℝ q13 q35)
   have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q68 rfl
   have q70 := Cash.Proof.preL A _ _ _ 1 (@Cash.Proof.epsL ℝ q13 q35)
   have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (Cash.Proof.preL (d K) _ _ _ 1 q70) rfl
   let q72 := Cash.Proof.pre B 1 q35
   let q73 := Cash.Proof.leaf ⟨1, 0, 0⟩ q72
   let q74 := Cash.Proof.pre A 1 q35
   let q75 := Cash.Proof.pre (d K) 1 q74
   let q76 := Cash.Proof.leaf ⟨1, 0, 1⟩ q75
   have q77 := Cash.Proof.mulL _ _ _ _ _ _ q69 q71 (@Cash.Proof.ajs ℝ q13 q73 q76)
   have q78 := Cash.Proof.normMul _ _ _ _ _ q67 (@Cash.Proof.normAtom ℝ q13 y) q77
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q13 q75) (@Eq.refl Bool true)
   have q80 := Cash.Proof.preL (d K) _ _ _ 1 (Cash.Proof.preL A _ _ _ 1 q49)
   have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q80 rfl
   let q82 := Cash.Proof.pre A 1 (Cash.Proof.pre y 1 q39)
   let q83 := Cash.Proof.pre (d K) 1 q82
   let q84 := Cash.Proof.leaf ⟨1, 0, 1⟩ q83
   have q85 := Cash.Proof.mulR _ _ _ _ _ _ q79 q81 (@Cash.Proof.aj ℝ q13 q76 q84)
   have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q13 q72) rfl
   have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL B _ _ _ 1 q49) rfl
   have q88 := Cash.Proof.mulR _ _ _ _ _ _ q86 q87 (@Cash.Proof.ajs ℝ q13 q73 q56)
   have q89 := @Cash.Proof.aj ℝ q13 (Cash.Proof.node q76 q56) (Cash.Proof.node q73 q84)
   have q90 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q13 q76 q56) (@Cash.Proof.ajs ℝ q13 q84 q73) q89
   have q91 := Cash.Proof.normMul _ _ _ _ _ q78 (@Cash.Proof.normAdd ℝ _ _ t _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normAtom ℝ q13 t) (@Cash.Proof.aj ℝ _ _ _)) (Cash.Proof.mulL _ _ _ _ _ _ q85 q88 q90)
   have q92 := @Cash.Proof.cLeaf ℝ q13 q75 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q93 := @Cash.Proof.cLeaf ℝ q13 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q94 := Cash.Proof.leaf ⟨0, 1, 1⟩ q75
   have q95 := @Cash.Proof.both ℝ _ q76 q56 q94 (Cash.Proof.leaf ⟨0, 1, 0⟩ q55) Cash.Proof.z Cash.Proof.z Cash.Proof.z q92 q93 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q96 := @Cash.Proof.cLeaf ℝ q13 q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q97 := @Cash.Proof.cLeaf ℝ q13 q83 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   let q98 := Cash.Proof.leaf ⟨0, 1, 1⟩ q83
   have q99 := @Cash.Proof.both ℝ _ q73 q84 (Cash.Proof.leaf ⟨0, 1, 0⟩ q72) q98 Cash.Proof.z Cash.Proof.z Cash.Proof.z q96 q97 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q100 := Cash.Proof.both _ _ _ _ _ _ _ q95 q99 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q101 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q13 q12) (Cash.Proof.normNeg _ _ _ q91 q100) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q94 _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ q94 _))
     (@Cash.Proof.aj ℝ _ _ _))
   let q103 := Cash.Proof.pre q12 1 Cash.Proof.eps
   let q104 := Cash.Proof.leaf ⟨1, 0, 0⟩ q103
   have q105 := Cash.Proof.right1 _ _ _ _ _ q93 (@Cash.Proof.azr ℝ q13 q104)
   let q106 := Cash.Proof.node q94 q54
   have q107 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q13 q54 q94) q105 (@Cash.Proof.aj ℝ q13 q106 q104)
   have q108 := @Cash.Proof.aj ℝ q13 (Cash.Proof.node q106 q104) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q72) q98)
   have q110 := @Cash.Proof.azr ℝ q13 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps))
   have q111 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q13 B) q34 q110
   have q112 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q111 hb
   let q114 := |q11|
   let q115 := Cash.Proof.pre (log x) 1 Cash.Proof.eps
   have q116 := @Cash.Proof.cLeaf ℝ q13 q115 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q117 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q13 (log x)) q116
   let q118 := Cash.Proof.pre (log y) 1 Cash.Proof.eps
   let q119 := Cash.Proof.leaf ⟨1, 0, 0⟩ q118
   have q120 := @Cash.Proof.ajs ℝ q13 q119 (Cash.Proof.leaf ⟨0, 1, 0⟩ q115)
   have q121 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q13 (log y)) q117 q120
   let q122 := Cash.Proof.pre (offsetTerm K) 1 Cash.Proof.eps
   have q123 := @Cash.Proof.ajs ℝ q13 q119 (Cash.Proof.leaf ⟨1, 0, 0⟩ q122)
   have q124 := @Cash.Proof.aj ℝ q13 (Cash.Proof.leaf ⟨0, 1, 0⟩ q115) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q122) q119)
   have q125 := Cash.Proof.normAdd _ _ _ _ _ q121 (@Cash.Proof.normAtom ℝ q13 (offsetTerm K)) (Cash.Proof.left1 _ _ _ _ _ q123 q124)
   have q126 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q13 q115)
   have q127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q126 rfl
   have q128 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q13 q122)
   have q129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q128 rfl
   have q130 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q13 q118)
   have q131 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q130 rfl
   have q132 := Cash.Proof.mulR _ _ _ _ _ _ q129 q131 (@Cash.Proof.aj ℝ _ _ _)
   have q133 := Cash.Proof.mulR _ _ _ _ _ _ q127 q132 (@Cash.Proof.aj ℝ _ _ _)
   have q134 := Cash.Proof.preL y _ _ _ 1 (@Cash.Proof.epsL ℝ q13 q115)
   have q135 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q134 rfl
   have q136 := Cash.Proof.preL y _ _ _ 1 (@Cash.Proof.epsL ℝ q13 q122)
   have q137 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q136 rfl
   have q138 := Cash.Proof.preL y _ _ _ 1 (@Cash.Proof.epsL ℝ q13 q118)
   have q139 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q138 rfl
   have q140 := Cash.Proof.mulR _ _ _ _ _ _ q137 q139 (@Cash.Proof.ajs ℝ _ _ _)
   let q141 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 q115)
   let q142 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre y 1 q118)
   let q143 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre y 1 q122)
   have q144 := @Cash.Proof.ajs ℝ q13 q141 (Cash.Proof.node q142 q143)
   have q145 := Cash.Proof.mulL _ _ _ _ _ _ q133 (Cash.Proof.mulR _ _ _ _ _ _ q135 q140 q144) (@Cash.Proof.both ℝ _ _ _ _ q141 _ _ _ (@Cash.Proof.right0 ℝ _ q142 q143 _ _ _ (@Cash.Proof.aj ℝ _ _ q142) (@Cash.Proof.aj ℝ _ _ q143))
     (@Cash.Proof.ajs ℝ _ _ q141) (@Cash.Proof.aj ℝ _ _ _))
   have q146 := @Cash.Proof.cLeaf ℝ q13 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q147 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q13 y) q146
   have q148 := @Cash.Proof.aj ℝ q13 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q35)
   have q149 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q13 x) q147 q148
   have q150 := @Cash.Proof.epsL ℝ q13 (Cash.Proof.pre x 1 Cash.Proof.eps)
   have q151 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (Cash.Proof.preL (d K) _ _ _ 1 q150) rfl
   have q152 := Cash.Proof.normMul _ _ _ _ _ q63 (@Cash.Proof.normAtom ℝ q13 x) q151
   let q153 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q154 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q13 q153)
   have q155 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (Cash.Proof.preL (d K) _ _ _ 1 q154) (@Eq.refl Bool true)
   have q156 := Cash.Proof.normMul _ _ _ _ _ q152 (@Cash.Proof.normAtom ℝ q13 q4) q155
   have q157 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q149 q125 q145) q156 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ q141 _ _ _ _ (@Cash.Proof.aj ℝ _ q141 _) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ _ _))
   let q158 := Cash.Proof.pre x 1 q153
   let q159 := Cash.Proof.pre (d K) 1 q158
   let q160 := Cash.Proof.leaf ⟨1, 0, 1⟩ q159
   let q161 := Cash.Proof.node q141 q160
   let q162 := Cash.Proof.pre q6 1 Cash.Proof.eps
   let q163 := Cash.Proof.leaf ⟨1, 0, 0⟩ q162
   let q164 := Cash.Proof.node q163 q161
   let q165 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 q122)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 q118))
   have q166 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q13 q161 q163) (@Cash.Proof.aj ℝ q13 q164 q165)
   let q167 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 q115)) q142) q143
   let q168 := Cash.Proof.node q164 q165
   have q169 := Cash.Proof.left1 _ _ _ _ _ q166 (@Cash.Proof.aj ℝ q13 q167 q168)
   have q170 := @Cash.Proof.aj ℝ q13 q18 (Cash.Proof.node q167 q168)
   have q171 := Cash.Proof.normAdd _ _ _ _ _ q157 (@Cash.Proof.normAdd ℝ _ q6 q8 _ q18 _ (@Cash.Proof.normAtom ℝ _ q6) (@Cash.Proof.normAtom ℝ q13 q8) (@Cash.Proof.ajs ℝ _ _ q18)) (Cash.Proof.right1 _ _ _ _ _ q169 q170)
   have q172 := @Cash.Proof.cLeaf ℝ q13 (Cash.Proof.pre y 1 q122) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q173 := @Cash.Proof.cLeaf ℝ q13 (Cash.Proof.pre x 1 q115) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q174 := @Cash.Proof.cLeaf ℝ q13 (Cash.Proof.pre y 1 q118) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q175 := Cash.Proof.both _ _ _ _ _ _ _ q173 q174 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q176 := Cash.Proof.both _ _ _ _ _ _ _ q175 q172 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q177 := @Cash.Proof.cLeaf ℝ q13 (Cash.Proof.pre y 1 q115) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q178 := @Cash.Proof.cLeaf ℝ q13 (Cash.Proof.pre x 1 q122) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q179 := @Cash.Proof.cLeaf ℝ q13 (Cash.Proof.pre x 1 q118) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q180 := Cash.Proof.both _ _ _ _ _ _ _ q178 q179 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q181 := Cash.Proof.both _ _ _ _ _ _ _ q177 q180 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q182 := Cash.Proof.both _ _ _ _ _ _ _ q176 q181 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q183 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normMul _ _ _ _ _ q149 q125 q145) q182
   have q184 := @Cash.Proof.left0 ℝ _ q141 q160 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre y 1 q115)) Cash.Proof.z q160 q177 (@Cash.Proof.azl ℝ q13 q160)
   have q185 := Cash.Proof.left1 _ _ _ _ _ q184 (@Cash.Proof.aj ℝ q13 q163 q160)
   let q186 := Cash.Proof.node q163 q160
   have q187 := Cash.Proof.both _ _ _ _ _ _ _ q185 q180 (@Cash.Proof.azr ℝ q13 q186)
   have q188 := Cash.Proof.both _ _ _ _ _ _ _ q176 q187 (@Cash.Proof.azl ℝ q13 q186)
   have q189 := @Cash.Proof.left1 ℝ _ q18 (Cash.Proof.node q167 q168) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 q115)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 q118)))
     (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 q122))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre y 1 q115)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 q122)) (Cash.Proof.leaf ⟨0, 1, 0⟩
     (Cash.Proof.pre x 1 q118))))) q186 (Cash.Proof.node q18 q186) q188 (@Cash.Proof.aj ℝ q13 q18 q186)
   let q190 := Cash.Proof.pre q9 1 Cash.Proof.eps
   have q191 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q13 q190)
   have q192 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (Cash.Proof.preL (d K) _ _ _ 1 q191) (@Eq.refl Bool true)
   have q193 := Cash.Proof.normMul _ _ _ _ _ q152 (@Cash.Proof.normAtom ℝ q13 q9) q192
   let q194 := Cash.Proof.pre x 1 q190
   let q195 := Cash.Proof.pre (d K) 1 q194
   have q196 := @Cash.Proof.cLeaf ℝ q13 q195 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q197 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q171 q183 q189) (Cash.Proof.normNeg _ _ _ q193 q196) (@Cash.Proof.left0 ℝ _ q18 q186 _ _ _ (@Cash.Proof.ajs ℝ _ q18 _) (@Cash.Proof.aj ℝ _ _ q186))
   have q198 := @Cash.Proof.cLeaf ℝ q13 q162 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q199 := @Cash.Proof.normNeg ℝ _ q6 q163 (Cash.Proof.leaf ⟨0, 1, 0⟩ q162) (@Cash.Proof.normAtom ℝ q13 q6) q198
   have q200 := Cash.Proof.left0 _ _ _ _ _ q198 (@Cash.Proof.azl ℝ q13 q160)
   let q201 := Cash.Proof.leaf ⟨0, 1, 1⟩ q195
   have q202 := @Cash.Proof.aj ℝ q13 (Cash.Proof.node q201 q18) q160
   have q203 := Cash.Proof.normSub _ _ _ _ _ q197 q199 (Cash.Proof.left1 _ _ _ _ _ q200 q202)
   have q204 := Cash.Proof.normSub _ _ _ _ _ q203 q16 (@Cash.Proof.left0 ℝ _ _ q160 q19 _ _ (@Cash.Proof.left0 ℝ _ q201 q18 q19 _ _ (@Cash.Proof.aj ℝ _ q201 q19) (@Cash.Proof.aj ℝ _ _ q18)) (@Cash.Proof.aj ℝ _ _ q160))
   have q205 := @Cash.Proof.cLeaf ℝ q13 q103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q206 := Cash.Proof.leaf ⟨0, 1, 0⟩ q103
   have q207 := @Cash.Proof.normNeg ℝ _ q12 q104 q206 (@Cash.Proof.normAtom ℝ q13 q12) q205
   let q208 := Cash.Proof.node q201 q19
   let q209 := Cash.Proof.node q206 q18
   have q210 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q13 q18 q206) (@Cash.Proof.aj ℝ q13 q208 q209)
   have q211 := @Cash.Proof.aj ℝ q13 (Cash.Proof.node q208 q209) q160
   have q212 := Cash.Proof.normSub _ _ _ _ _ q204 q207 (Cash.Proof.left0 _ _ _ _ _ q210 q211)
   have q214 := fun (q113 : q114 = q11) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q212 q113
   have q216 := @Cash.Proof.cLeaf ℝ q13 q159 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q217 := @Cash.Proof.cLeaf ℝ q13 q195 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   let q218 := Cash.Proof.leaf ⟨1, 0, 1⟩ q195
   have q219 := @Cash.Proof.both ℝ _ q201 q19 q218 q23 Cash.Proof.z Cash.Proof.z Cash.Proof.z q217 q21 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q220 := Cash.Proof.both _ _ _ _ _ _ _ q219 q22 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q221 := Cash.Proof.both _ _ _ _ _ _ _ q220 q216 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q222 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q204 q221) q207 (@Cash.Proof.left0 ℝ _ _ _ q206 _ _ (@Cash.Proof.left1 ℝ _ _ q24 q206 _ _ (@Cash.Proof.ajs ℝ _ q24 q206) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ _ _))
   have q224 := fun (q215 : q114 = -q11) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q222 q215
   have q225 := And.right (And.right (@Cash.Rules.abs_rule ℝ q13 q11))
   let q227 := Cash.Proof.leaf ⟨0, 1, 1⟩ q159
   have q228 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q13 q53) (@Eq.refl Bool true)
   have q229 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q13 q55) rfl
   let q230 := Cash.Proof.leaf ⟨0, 2, 0⟩ q53
   have q231 := @Cash.Proof.aj ℝ q13 q230 (Cash.Proof.leaf ⟨2, 0, 0⟩ q55)
   have q232 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q38 q48 q57) (@Cash.Proof.hpos ℝ q13 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q228 q229 q231)
   have q233 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q13 q75) rfl
   have q234 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q13 q103) (@Eq.refl Bool true)
   have q235 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q13 q55) rfl
   let q236 := Cash.Proof.leaf ⟨2, 0, 0⟩ q103
   let q237 := Cash.Proof.leaf ⟨0, 2, 0⟩ q55
   have q238 := Cash.Proof.mulL _ _ _ _ _ _ q234 q235 (@Cash.Proof.aj ℝ q13 q236 q237)
   let q239 := Cash.Proof.leaf ⟨0, 1, 0⟩ q75
   let q240 := Cash.Proof.node q236 q237
   have q241 := Cash.Proof.mulL _ _ _ _ _ _ q233 q238 (@Cash.Proof.aj ℝ q13 q239 q240)
   have q242 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q13 q72) rfl
   have q243 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q13 q83) (@Eq.refl Bool true)
   let q244 := Cash.Proof.leaf ⟨0, 1, 0⟩ q83
   have q245 := @Cash.Proof.aj ℝ q13 (Cash.Proof.leaf ⟨0, 2, 0⟩ q72) q244
   let q246 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ q72) q244
   have q247 := @Cash.Proof.aj ℝ q13 (Cash.Proof.node q239 q240) q246
   have q248 := Cash.Proof.mulL _ _ _ _ _ _ q241 (Cash.Proof.mulL _ _ _ _ _ _ q242 q243 q245) q247
   have q250 := @Cash.Proof.cLeaf ℝ q13 q55 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q251 := @Cash.Proof.right1 ℝ _ q236 q237 (Cash.Proof.leaf ⟨2, 0, 0⟩ q55) Cash.Proof.z q236 q250 (@Cash.Proof.azr ℝ q13 q236)
   let q252 := Cash.Proof.node q239 q230
   have q253 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q13 q230 q239) q251 (@Cash.Proof.aj ℝ q13 q252 q236)
   have q254 := @Cash.Proof.aj ℝ q13 (Cash.Proof.node q252 q236) q246
   have q256 := @Cash.Proof.azr ℝ q13 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d K) 1 Cash.Proof.eps))
   have q257 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q13 (d K)) q34 q256
   have q258 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q257 dpos
   have q259 := @Cash.Proof.cLeaf ℝ q13 q190 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q260 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q13 q9) q259
   have q261 := @Cash.Proof.ajs ℝ q13 (Cash.Proof.leaf ⟨1, 0, 0⟩ q153) (Cash.Proof.leaf ⟨0, 1, 0⟩ q190)
   have q262 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q13 q4) q260 q261
   have q263 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q191 rfl
   have q264 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q154 rfl
   let q265 := Cash.Proof.leaf ⟨0, 1, 0⟩ q194
   let q266 := Cash.Proof.leaf ⟨1, 0, 0⟩ q158
   have q267 := Cash.Proof.mulR _ _ _ _ _ _ q263 q264 (@Cash.Proof.ajs ℝ q13 q265 q266)
   have q268 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q13 x) q262 q267
   have q269 := @Cash.Proof.cLeaf ℝ q13 q158 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q270 := @Cash.Proof.cLeaf ℝ q13 q194 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q271 := @Cash.Proof.both ℝ _ q266 q265 (Cash.Proof.leaf ⟨0, 1, 0⟩ q158) (Cash.Proof.leaf ⟨1, 0, 0⟩ q194) Cash.Proof.z Cash.Proof.z Cash.Proof.z q269 q270 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q272 := @Cash.Proof.cLeaf ℝ q13 q158 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q273 := @Cash.Proof.cLeaf ℝ q13 q194 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q274 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q158) (Cash.Proof.leaf ⟨1, 0, 0⟩ q194) q266 q265 Cash.Proof.z Cash.Proof.z Cash.Proof.z q272 q273 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q275 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q268 q271) q274
   let q276 := x * (q4 - q9)
   let q277 := |q276|
   let q278 := Cash.Proof.pre q277 1 Cash.Proof.eps
   let q279 := Cash.Proof.leaf ⟨1, 0, 0⟩ q278
   have q280 := @Cash.Proof.aj ℝ q13 q266 (Cash.Proof.node q265 q279)
   have q281 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q13 q279 q265) q280
   have q282 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q13 q277) q275 q281
   have q283 := @And.right (0 ≤ |q276|) (q276 ≤ |q276| ∧ -q276 ≤ |q276| ∧ (|q276| = q276 ∨ |q276| = -q276)) (@Cash.Rules.abs_rule ℝ q13 q276)
   have q284 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q282 (And.left (And.right q283))
   have q285 := @Cash.Proof.preL ℝ _ (d K) Cash.Proof.eps q158 q158 1 (@Cash.Proof.epsL ℝ q13 q158)
   have q286 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q285 (@Eq.refl Bool true)
   have q287 := @Cash.Proof.preL ℝ _ (d K) Cash.Proof.eps q194 q194 1 (@Cash.Proof.epsL ℝ q13 q194)
   have q288 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q287 (@Eq.refl Bool true)
   have q289 := @Cash.Proof.preL ℝ _ (d K) Cash.Proof.eps q278 q278 1 (@Cash.Proof.epsL ℝ q13 q278)
   have q290 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q289 (@Eq.refl Bool true)
   let q291 := Cash.Proof.leaf ⟨0, 1, 0⟩ q195
   let q292 := Cash.Proof.pre (d K) 1 q278
   let q293 := Cash.Proof.leaf ⟨1, 0, 0⟩ q292
   have q294 := Cash.Proof.mulR _ _ _ _ _ _ q288 q290 (@Cash.Proof.aj ℝ q13 q291 q293)
   let q295 := Cash.Proof.leaf ⟨1, 0, 0⟩ q159
   let q296 := Cash.Proof.node q291 q293
   have q297 := Cash.Proof.mulR _ _ _ _ _ _ q286 q294 (@Cash.Proof.ajs ℝ q13 q295 q296)
   have q298 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q13 q72) rfl
   have q299 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q112 q38 q69) (@Cash.Proof.hpos ℝ q13 (⟨2, 0, 0⟩) rfl) q298
   have q300 := @Cash.Proof.aj ℝ q13 (Cash.Proof.leaf ⟨2, 0, 0⟩ q72) q295
   have q301 := @Cash.Proof.aj ℝ q13 q296 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q72) q295)
   have q302 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q299 (Cash.Proof.hmul _ _ _ _ _ q258 q284 q297) (Cash.Proof.right1 _ _ _ _ _ q300 q301)
   have q303 := @Cash.Proof.cLeaf ℝ q13 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q304 := @Cash.Proof.both ℝ _ q23 q24 q19 q18 Cash.Proof.z Cash.Proof.z Cash.Proof.z q15 q303 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   let q305 := Cash.Proof.node q19 q18
   have q306 := @Cash.Proof.normNeg ℝ _ (-q26) (Cash.Proof.node q23 q24) q305 (@Cash.Proof.normNeg _ q13 _ _ _ q20 q25) q304
   have q307 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q13 q27) q306 (@Cash.Proof.ajs ℝ q13 q29 q305)
   have q308 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q307 (And.left (And.right q32))
   have q309 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q13 q28) (@Eq.refl Bool true)
   have q310 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q13 q14) (@Eq.refl Bool true)
   have q311 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q13 q17) (@Eq.refl Bool true)
   let q312 := Cash.Proof.leaf ⟨0, 2, 0⟩ q14
   let q313 := Cash.Proof.leaf ⟨2, 0, 0⟩ q17
   have q314 := Cash.Proof.mulL _ _ _ _ _ _ q310 q311 (@Cash.Proof.aj ℝ q13 q312 q313)
   let q315 := Cash.Proof.leaf ⟨2, 0, 0⟩ q28
   have q316 := @Cash.Proof.aj ℝ q13 (Cash.Proof.node q312 q313) q315
   have q317 := Cash.Proof.hmul _ _ _ _ _ q308 (@Cash.Proof.hpos ℝ q13 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q314 q309 q316)
   have q318 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q302 q317 (@Cash.Proof.both ℝ _ q296 _ _ q315 _ _ _ (@Cash.Proof.both ℝ _ q291 q293 q312 q313 _ _ _ (@Cash.Proof.aj ℝ _ q291 q312) (@Cash.Proof.aj ℝ _ q293 q313)
     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.ajs ℝ _ _ q315) (@Cash.Proof.aj ℝ _ _ _))
   let q319 := Cash.Proof.node q291 q252
   have q320 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q13 q252 q291) (@Cash.Proof.aj ℝ q13 q319 q312)
   let q321 := Cash.Proof.node q236 q293
   have q322 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q13 q236 q293) (@Cash.Proof.aj ℝ q13 q321 q313)
   let q323 := Cash.Proof.node q319 q312
   let q324 := Cash.Proof.node q321 q313
   have q325 := Cash.Proof.both _ _ _ _ _ _ _ q320 q322 (@Cash.Proof.aj ℝ q13 q323 q324)
   have q326 := @Cash.Proof.cLeaf ℝ q13 q72 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q327 := Cash.Proof.node q244 q295
   have q328 := Cash.Proof.both _ _ _ _ _ _ _ q326 (@Cash.Proof.aj ℝ q13 q244 q295) (@Cash.Proof.azl ℝ q13 q327)
   have q329 := Cash.Proof.right1 _ _ _ _ _ q328 (@Cash.Proof.aj ℝ q13 q315 q327)
   have q330 := @Cash.Proof.aj ℝ q13 (Cash.Proof.node q323 q324) (Cash.Proof.node q315 q327)
   have q332 := @Cash.Proof.preR ℝ _ y q44 Cash.Proof.eps q44 1 (@Cash.Proof.epsR ℝ q13 q44)
   have q333 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q332 (@Eq.refl Bool true)
   have q334 := @Cash.Proof.normMul ℝ _ q43 y (Cash.Proof.leaf ⟨1, 0, 0⟩ q44) (Cash.Proof.leaf ⟨1, 0, 0⟩ q35) (Cash.Proof.leaf ⟨1, 0, 0⟩ q53) (@Cash.Proof.normAtom ℝ q13 q43) (@Cash.Proof.normAtom ℝ q13 y) q333
   have q335 := @Cash.Proof.cLeaf ℝ q13 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q336 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
   have q337 := @Cash.Proof.normNeg ℝ _ q27 q29 q336 (@Cash.Proof.normAtom ℝ q13 q27) q335
   have q338 := @Cash.Proof.aj ℝ q13 (Cash.Proof.leaf ⟨1, 0, 0⟩ q53) q336
   have q339 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q334 q337 q338) (@wakes_sub K qi1 _ S x hy)
   have q340 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q13 q53) rfl
   have q341 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q13 q28) rfl
   have q342 := @Cash.Proof.aj ℝ q13 (Cash.Proof.leaf ⟨2, 0, 0⟩ q53) (Cash.Proof.leaf ⟨0, 2, 0⟩ q28)
   have q343 := Cash.Proof.hmul _ _ _ _ _ q339 (@Cash.Proof.hpos ℝ q13 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q340 q341 q342)
   have q344 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 rfl
   have q345 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q13 A) (@Cash.Proof.normAtom ℝ q13 y) q344
   have q346 := @Cash.Proof.aj ℝ q13 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q39)
   have q347 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q13) (@Cash.Proof.normAtom ℝ q13 t) q346
   have q348 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q13 q74) rfl
   have q349 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL A _ _ _ 1 q49) rfl
   have q350 := Cash.Proof.mulR _ _ _ _ _ _ q348 q349 (@Cash.Proof.ajs ℝ _ _ _)
   have q351 := @Cash.Proof.cLeaf ℝ q13 q278 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q352 := Cash.Proof.leaf ⟨0, 1, 0⟩ q278
   have q353 := @Cash.Proof.normNeg ℝ _ q277 q279 q352 (@Cash.Proof.normAtom ℝ q13 q277) q351
   have q354 := @Cash.Proof.aj ℝ q13 (Cash.Proof.leaf ⟨1, 0, 0⟩ q74) q352
   have q355 := @Cash.Proof.aj ℝ q13 (Cash.Proof.leaf ⟨1, 0, 0⟩ q82) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q74) q352)
   have q356 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q345 q347 q350) q353 (Cash.Proof.left1 _ _ _ _ _ q354 q355)
   have q357 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q356 (a hy le lo)
   have q358 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q13 q82)
   have q359 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q358 rfl
   have q360 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q13 q74)
   have q361 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q360 rfl
   have q362 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q289 rfl
   let q363 := Cash.Proof.leaf ⟨1, 0, 0⟩ q75
   let q364 := Cash.Proof.leaf ⟨0, 1, 0⟩ q292
   have q365 := Cash.Proof.mulR _ _ _ _ _ _ q361 q362 (@Cash.Proof.aj ℝ q13 q363 q364)
   have q366 := @Cash.Proof.ajs ℝ q13 (Cash.Proof.leaf ⟨1, 0, 0⟩ q83) (Cash.Proof.node q363 q364)
   have q367 := Cash.Proof.hmul _ _ _ _ _ q258 q357 (Cash.Proof.mulR _ _ _ _ _ _ q359 q365 q366)
   have q368 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q343 q367 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ q363 q364 _ _ _ (@Cash.Proof.ajs ℝ _ _ q363) (@Cash.Proof.aj ℝ _ _ q364))
     (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q369 := @Cash.Proof.cLeaf ℝ q13 q75 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q370 := @Cash.Proof.cLeaf ℝ q13 q53 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q371 := @Cash.Proof.both ℝ _ q239 q230 q363 (Cash.Proof.leaf ⟨2, 0, 0⟩ q53) Cash.Proof.z Cash.Proof.z Cash.Proof.z q369 q370 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q372 := Cash.Proof.left1 _ _ _ _ _ q371 (@Cash.Proof.azr ℝ q13 q291)
   have q373 := Cash.Proof.left0 _ _ _ _ _ q372 (@Cash.Proof.aj ℝ q13 q291 q312)
   have q374 := @Cash.Proof.cLeaf ℝ q13 q292 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q375 := @Cash.Proof.left1 ℝ _ q236 q293 q364 Cash.Proof.z q236 q374 (@Cash.Proof.azr ℝ q13 q236)
   let q376 := Cash.Proof.node q236 q313
   have q377 := @Cash.Proof.left0 ℝ _ q321 q313 q364 q236 q376 q375 (@Cash.Proof.aj ℝ q13 q236 q313)
   let q378 := Cash.Proof.node q291 q312
   have q379 := Cash.Proof.both _ _ _ _ _ _ _ q373 q377 (@Cash.Proof.aj ℝ q13 q378 q376)
   have q380 := @Cash.Proof.cLeaf ℝ q13 q28 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q381 := @Cash.Proof.cLeaf ℝ q13 q83 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q382 := @Cash.Proof.left0 ℝ _ q244 q295 (Cash.Proof.leaf ⟨1, 0, 0⟩ q83) Cash.Proof.z q295 q381 (@Cash.Proof.azl ℝ q13 q295)
   have q383 := Cash.Proof.both _ _ _ _ _ _ _ q380 q382 (@Cash.Proof.azl ℝ q13 q295)
   have q384 := @Cash.Proof.aj ℝ q13 (Cash.Proof.node q378 q376) q295
   have q386 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q13 q195) (@Eq.refl Bool true)
   have q387 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q13 q14) rfl
   have q388 := @Cash.Proof.mulL ℝ _ q291 q312 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q201 q19 q208 q386 q387 (@Cash.Proof.aj ℝ q13 q201 q19)
   have q389 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q13 q103) rfl
   have q390 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q13 q17) rfl
   let q391 := Cash.Proof.node q104 q18
   have q392 := @Cash.Proof.mulL ℝ _ q236 q313 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q104 q18 q391 q389 q390 (@Cash.Proof.aj ℝ q13 q104 q18)
   have q393 := Cash.Proof.mulL _ _ _ _ _ _ q388 q392 (@Cash.Proof.aj ℝ q13 q208 q391)
   have q394 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q13 q159) (@Eq.refl Bool true)
   have q395 := @Cash.Proof.aj ℝ q13 (Cash.Proof.node q208 q391) q160
   have q397 := @Cash.Proof.cLeaf ℝ q13 q159 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q398 := Cash.Proof.both _ _ _ _ _ _ _ q196 q15 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q399 := @Cash.Proof.cLeaf ℝ q13 q103 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q400 := @Cash.Proof.both ℝ _ q206 q24 q104 q18 Cash.Proof.z Cash.Proof.z Cash.Proof.z q399 q303 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q401 := @Cash.Proof.both ℝ _ (Cash.Proof.node q218 q23) (Cash.Proof.node q206 q24) q208 q391 Cash.Proof.z Cash.Proof.z Cash.Proof.z q398 q400 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q402 := Cash.Proof.both _ _ _ _ _ _ _ q401 q397 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q407 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q277 q276 q279 _ _ (@Cash.Proof.normAtom ℝ q13 q277) (Cash.Proof.normNeg _ _ _ q268 q271) (@Cash.Proof.right1 ℝ _ _ _ q279 _ _ (@Cash.Proof.ajs ℝ _ q279 _)
     (@Cash.Proof.aj ℝ _ _ _))) (And.left q283)
   have q408 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q285 rfl
   have q409 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q287 rfl
   let q410 := Cash.Proof.leaf ⟨1, 0, 0⟩ q195
   have q411 := Cash.Proof.mulR _ _ _ _ _ _ q409 q290 (@Cash.Proof.aj ℝ q13 q410 q293)
   have q412 := @Cash.Proof.ajs ℝ q13 (Cash.Proof.leaf ⟨0, 1, 0⟩ q159) (Cash.Proof.node q410 q293)
   have q413 := Cash.Proof.hmul _ _ _ _ _ q258 q407 (Cash.Proof.mulR _ _ _ _ _ _ q408 q411 q412)
   have q414 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q13 q159) rfl
   have q415 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q13 q195) rfl
   have q416 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q13 q292) (@Eq.refl Bool true)
   let q417 := Cash.Proof.leaf ⟨1, 0, 1⟩ q292
   have q418 := Cash.Proof.mulL _ _ _ _ _ _ q415 q416 (@Cash.Proof.aj ℝ q13 q218 q417)
   have q419 := @Cash.Proof.aj ℝ q13 (Cash.Proof.node q218 q417) q227
   have q420 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q413 (@Cash.Proof.hpos ℝ q13 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q418 q414 q419)
   have q421 := @Cash.Proof.left1 ℝ _ q73 q160 q227 Cash.Proof.z q73 q216 (@Cash.Proof.azr ℝ q13 q73)
   have q422 := @Cash.Proof.left0 ℝ _ q201 q19 q218 Cash.Proof.z q19 q217 (@Cash.Proof.azl ℝ q13 q19)
   let q423 := Cash.Proof.node q206 q417
   have q424 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q13 q206 q417) (@Cash.Proof.aj ℝ q13 q423 q18)
   let q425 := Cash.Proof.node q423 q18
   have q426 := Cash.Proof.both _ _ _ _ _ _ _ q422 q424 (@Cash.Proof.aj ℝ q13 q19 q425)
   have q427 := @Cash.Proof.aj ℝ q13 (Cash.Proof.node q19 q425) q73
   have q429 := @Cash.Proof.right0 ℝ _ q206 q417 q104 Cash.Proof.z q417 q205 (@Cash.Proof.azl ℝ q13 q417)
   let q430 := Cash.Proof.node q417 q18
   have q431 := @Cash.Proof.right0 ℝ _ q423 q18 q104 q417 q430 q429 (@Cash.Proof.aj ℝ q13 q417 q18)
   let q432 := Cash.Proof.node q106 q19
   have q433 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q13 q106 q19) q431 (@Cash.Proof.aj ℝ q13 q432 q430)
   have q434 := @Cash.Proof.cLeaf ℝ q13 q72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q435 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q72) q98 q73 Cash.Proof.z q98 q434 (@Cash.Proof.azl ℝ q13 q98)
   have q436 := @Cash.Proof.aj ℝ q13 (Cash.Proof.node q432 q430) q98
   have q438 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q13 q83) rfl
   have q439 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q13 q75) rfl
   have q440 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q13 q292) rfl
   let q441 := Cash.Proof.leaf ⟨0, 1, 1⟩ q292
   have q442 := Cash.Proof.mulL _ _ _ _ _ _ q439 q440 (@Cash.Proof.aj ℝ q13 q76 q441)
   have q443 := @Cash.Proof.aj ℝ q13 (Cash.Proof.node q76 q441) q84
   have q444 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q367 (@Cash.Proof.hpos ℝ q13 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q442 q438 q443)
   have q445 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q339 q444 (@Cash.Proof.both ℝ _ _ q336 _ q84 _ _ _ (@Cash.Proof.right0 ℝ _ q76 q441 _ _ _ (@Cash.Proof.ajs ℝ _ _ q76) (@Cash.Proof.aj ℝ _ _ q441)) (@Cash.Proof.aj ℝ _ q336 q84)
     (@Cash.Proof.aj ℝ _ _ _))
   have q446 := @Cash.Proof.cLeaf ℝ q13 q292 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q447 := @Cash.Proof.left0 ℝ _ q417 q18 q441 Cash.Proof.z q18 q446 (@Cash.Proof.azl ℝ q13 q18)
   have q448 := @Cash.Proof.cLeaf ℝ q13 q75 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q449 := @Cash.Proof.cLeaf ℝ q13 q53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q450 := @Cash.Proof.both ℝ _ q94 q54 q76 (Cash.Proof.leaf ⟨1, 0, 0⟩ q53) Cash.Proof.z Cash.Proof.z Cash.Proof.z q448 q449 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q451 := Cash.Proof.left0 _ _ _ _ _ q450 (@Cash.Proof.azl ℝ q13 q19)
   have q452 := Cash.Proof.both _ _ _ _ _ _ _ q451 q447 (@Cash.Proof.aj ℝ q13 q19 q18)
   have q453 := @Cash.Proof.cLeaf ℝ q13 q83 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q454 := @Cash.Proof.right1 ℝ _ q336 q84 q98 Cash.Proof.z q336 q453 (@Cash.Proof.azr ℝ q13 q336)
   have q455 := @Cash.Proof.both ℝ _ (Cash.Proof.node q432 q430) q98 (Cash.Proof.node (Cash.Proof.node q76 (Cash.Proof.leaf ⟨1, 0, 0⟩ q53)) q441) (Cash.Proof.node q336 q84) q305 q336 (Cash.Proof.node q305 q336) q452 q454
     (@Cash.Proof.aj ℝ q13 q305 q336)
   have q458 := fun (q1 : ¬q12 ≤ (d K / 2 * A + B) * y * (1 + t)) => have q102 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q101 (@Cash.Proof.negLE ℝ _ q12 _ q1) :); have q109 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _
     (Cash.Proof.hmul _ _ _ _ _ q38 q48 q57) q102 (Cash.Proof.right0 _ _ _ _ _ q107 q108) :); have q249 := (Cash.Proof.hmul _ _ _ _ _ q102 (@Cash.Proof.hpos ℝ q13 (⟨2, 0, 0⟩) rfl) q248 :);
     have q255 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q232 q249 (Cash.Proof.right0 _ _ _ _ _ q253 q254) :); have q331 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q255 q318
     (Cash.Proof.both _ _ _ _ _ _ _ q325 q329 q330) :); have q385 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q331 q368 (Cash.Proof.both _ _ _ _ _ _ _ q379 q383 q384) :);
     have q396 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q385 (@Cash.Proof.hpos ℝ q13 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q393 q394 q395) :); have q404 := (fun (q226 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node
     (Cash.Proof.node (Cash.Proof.node q218 q23) (Cash.Proof.node q206 q24)) q227)) => have q403 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q226 q396 q402 :); (Cash.Proof.hfalse q403 :) :); have q405 := (Or.resolve_right
     (Or.imp q214 q224 (And.right q225)) q404 :); have q406 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q112 q38 q69) q405 (@Cash.Proof.right1 ℝ _ _ q160 q73 _ _ (@Cash.Proof.aj ℝ _ q73 q160)
     (@Cash.Proof.aj ℝ _ _ _)) :); have q428 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q406 q420 (Cash.Proof.both _ _ _ _ _ _ _ q426 q421 q427) :);
     have q437 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q109 q428 (Cash.Proof.both _ _ _ _ _ _ _ q433 q435 q436) :); have q456 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q437 q445 q455 :);
     have q457 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q33 q456 (@Cash.Proof.both ℝ _ _ q29 q305 q336 _ _ _ q304 q335 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)) :); (Cash.Proof.hfalse q457 :)
   exact Classical.byContradiction q458)

def traceDue (A B : Band) (i j : ℝ) :=
  exp (i/2) * exp (j/2) *
    (pole (shift A i) (shift B j) -
      stubs K ((cut j).unram L) (cut j).js (shift A i) (shift B j))

set_option maxHeartbeats 4000000 in
lemma trace_cost (D : ℝ) (hd : 10 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A B : Band} {i j : ℝ}, Shelf D A → Shelf D B →
      0 ≤ i → 2*D^2 ≤ j-i →
      |kernel K A B i j - traceDue K L A B i j| ≤
        C * (exp (-(j-i)/2) * (1+2*(j-i))) := by
  obtain ⟨C,hc,h⟩ := blemish_cost K L
  refine ⟨4*C*D,by (set_option backward.isDefEq.respectTransparency false in
                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                    let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                    have q4 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre C 1 Cash.Proof.eps)
                    have q5 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q4 rfl
                    have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 4) (@Cash.Proof.normAtom ℝ q3 C) q5
                    have q7 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre D 1 Cash.Proof.eps)
                    have q8 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q7) rfl
                    have q9 := Cash.Proof.normMul _ _ _ _ _ q6 (@Cash.Proof.normAtom ℝ q3 D) q8
                    let q10 := Cash.Proof.pre C 1 (Cash.Proof.pre D 1 Cash.Proof.eps)
                    have q11 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                    have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q9 q11) (@Cash.Proof.azl ℝ _ _)
                    have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                    have q15 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 Cash.Proof.eps))
                    have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 C) q14 q15
                    have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 hc
                    have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                    have q19 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨10, 0, 0⟩) rfl) q18
                    have q20 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                    have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 10) q20
                    have q22 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
                    have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 D) q21 q22
                    have q24 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 hd
                    have q25 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps))
                    have q26 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q19 q24 (Cash.Proof.right0 _ _ _ _ _ q20 q25)
                    have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q7) rfl
                    have q28 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q17 q26 q27
                    have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q10) rfl
                    have q30 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q28 (@Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl) q29
                    have q31 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                    have q33 := fun (q1 : ¬0 < 4 * C * D) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (Cash.Proof.negLT _ _ _ q1) :); have q32 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q13 q30 q31 :);
                      (Cash.Proof.hfalse q32 :)
                    exact Classical.byContradiction q33),?_⟩
  intro A B i j a b hi gap
  let X := shift A i
  let Y := shift B j
  let t := 2*(j-i)
  obtain ⟨xy,lo⟩ := a.far b gap
  have lx : u Y < v X := (inv_lt_inv₀ Y.pos X.pos').mpr xy
  have elo : exp (-t) ≤ v Y / u X := by
    rw [v,u,inv_div_inv]
    simpa [t] using lo
  have hY : u Y ≤ exp (-j)*D := by rw [u_shift]; (set_option backward.isDefEq.respectTransparency false in
                                                  let q2 := rexp (-j)
                                                  let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                  have q4 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (u B) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (u B)) q4
                                                  have q6 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (u B) 1 Cash.Proof.eps))
                                                  have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 D) q5 q6
                                                  have q8 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q7 (Shelf.u_le b)
                                                  have q9 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                    (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (exp_pos (-j))
                                                  have q10 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre D 1 Cash.Proof.eps)
                                                  have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q2 _ _ _ 1 q10) rfl
                                                  have q12 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (u B) 1 Cash.Proof.eps)
                                                  have q13 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q2 _ _ _ 1 q12) rfl
                                                  have q14 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre (u B) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1
                                                    (Cash.Proof.pre D 1 Cash.Proof.eps)))
                                                  have q15 := Cash.Proof.hmul _ _ _ _ _ q8 q9 (Cash.Proof.mulL _ _ _ _ _ _ q13 q11 q14)
                                                  have q16 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (u B) 1 Cash.Proof.eps)
                                                  have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q16) rfl
                                                  have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) (@Cash.Proof.normAtom ℝ q3 (u B)) q17
                                                  have q19 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre D 1 Cash.Proof.eps)
                                                  have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q19) rfl
                                                  have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) (@Cash.Proof.normAtom ℝ q3 D) q20
                                                  have q22 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre q2 1 (Cash.Proof.pre D 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q23 := Cash.Proof.normSub _ _ _ _ _ q18 (Cash.Proof.normNeg _ _ _ q21 q22) (@Cash.Proof.ajs ℝ _ _ _)
                                                  have q26 := fun (q1 : ¬q2 * u B ≤ q2 * D) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q23 (Cash.Proof.negLE _ _ _ q1) :);
                                                    have q25 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q15 q24 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q22 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :);
                                                    (Cash.Proof.hfalse q25 :)
                                                  exact Classical.byContradiction q26)
  let r := C * (exp (-j)*D) * (1+t)
  let f := blemish K L j t
  have cost (x y) (xh : x ∈ Set.Icc (v X) (u X)) (yh : y ∈ Set.Icc (v Y) (u Y)) :
      |f x y| ≤ r := by
    have hx := (vp X).trans_le xh.1
    have hy := (vp Y).trans_le yh.1
    refine (h (by (set_option backward.isDefEq.respectTransparency false in
                   let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                   have q3 := Cash.Proof.preB D _ _ _ 1 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
                   have q4 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q3 rfl
                   have q5 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q2 D)
                   let q6 := Cash.Proof.pre D 2 Cash.Proof.eps
                   have q7 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q6) rfl
                   have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 2) (Cash.Proof.powDouble _ _ _ _ q5 q4) q7
                   have q9 := @Cash.Proof.cLeaf ℝ q2 q6 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                   let q10 := Cash.Proof.pre i 1 Cash.Proof.eps
                   have q11 := @Cash.Proof.cLeaf ℝ q2 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 i) q11
                   let q13 := Cash.Proof.pre j 1 Cash.Proof.eps
                   let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                   have q15 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) q14
                   have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 j) q12 q15
                   have q17 := @Cash.Proof.ajs ℝ q2 q14 (Cash.Proof.leaf ⟨0, 2, 0⟩ q6)
                   have q18 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ q6) q14) (Cash.Proof.leaf ⟨1, 0, 0⟩ q13)
                   have q19 := Cash.Proof.normSub _ _ _ _ _ q16 (Cash.Proof.normNeg _ _ _ q8 q9) (Cash.Proof.left0 _ _ _ _ _ q17 q18)
                   have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 gap
                   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q2 q13) rfl
                   have q22 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q6) rfl
                   have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q2 q10) rfl
                   have q24 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6) (Cash.Proof.leaf ⟨0, 1, 1⟩ q10)
                   have q25 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q6) (Cash.Proof.leaf ⟨0, 1, 1⟩ q10)) (Cash.Proof.leaf ⟨1, 0, 1⟩ q13)
                   have q26 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q22 q23 q24) q21 q25
                   have q27 := Cash.Proof.hmul _ _ _ _ _ q20 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl) q26
                   have q28 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q2 q10) rfl
                   have q29 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q13) rfl
                   have q30 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 2, 0⟩ q10) (Cash.Proof.leaf ⟨2, 0, 0⟩ q13)
                   have q31 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 2) q16 (Cash.Proof.mulR _ _ _ _ _ _ q28 q29 q30)
                   have q32 := @Cash.Proof.cLeaf ℝ q2 q10 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                   have q33 := @Cash.Proof.cLeaf ℝ q2 q13 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                   have q34 := Cash.Proof.both _ _ _ _ _ _ _ q32 q33 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                   have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q31 q34) (@Cash.Proof.azl ℝ _ _)
                   have q37 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q2 q10) rfl
                   have q38 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q2 q13) rfl
                   have q39 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 1⟩ q10) (Cash.Proof.leaf ⟨0, 1, 1⟩ q13)
                   have q42 := @Cash.Proof.cLeaf ℝ q2 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q44 := fun (q1 : ¬0 ≤ t) => have q36 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q35 (Cash.Proof.negLE _ _ _ q1) :); have q40 := (Cash.Proof.hmul _ _ _ _ _ q36 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 3⟩) rfl)
                     (Cash.Proof.mulL _ _ _ _ _ _ q37 q38 q39) :); have q41 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q27 q40 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                     (@Cash.Proof.cLeaf ℝ _ q10 _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.cLeaf ℝ _ q13 _ _ rfl) (@Cash.Proof.azr ℝ _ _)) :); have q43 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hsq _ _ q4) q41 q42 :);
                     (Cash.Proof.hfalse q43 :)
                   exact Classical.byContradiction q44) : 0 ≤ t) (by (set_option backward.isDefEq.respectTransparency false in
                                                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                      let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                      have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                      have q5 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i 1 Cash.Proof.eps))
                                                                      have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 i) q4 q5
                                                                      have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 hi
                                                                      have q8 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre i 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                      have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 i) q8
                                                                      have q10 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre j 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre i 1 Cash.Proof.eps))
                                                                      have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 j) q9 q10
                                                                      have q12 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre i 1 Cash.Proof.eps)
                                                                      have q13 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q12 rfl
                                                                      have q14 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre j 1 Cash.Proof.eps)
                                                                      have q15 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q14 rfl
                                                                      have q16 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre i 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre j 1 Cash.Proof.eps))
                                                                      have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) q11 (Cash.Proof.mulR _ _ _ _ _ _ q13 q15 q16)
                                                                      have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 j) q15
                                                                      have q19 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre j 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                      have q20 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre i 1 Cash.Proof.eps))
                                                                      have q21 := Cash.Proof.normSub _ _ _ _ _ q17 (Cash.Proof.normNeg _ _ _ q18 q19) (Cash.Proof.left1 _ _ _ _ _ q19 q20)
                                                                      have q23 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre i 1 Cash.Proof.eps)
                                                                      have q24 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) q23 rfl
                                                                      have q27 := fun (q1 : ¬t ≤ 2 * j) => have q22 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q21 (Cash.Proof.negLE _ _ _ q1) :);
                                                                        have q25 := (Cash.Proof.hmul _ _ _ _ _ q22 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q24 :); have q26 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q25 q8 :);
                                                                        (Cash.Proof.hfalse q26 :)
                                                                      exact Classical.byContradiction q27)) hy ((yh.2.trans lx.le).trans xh.1) (elo.trans ?_)).trans ?_

    · gcongr

      · exact yh.1
      · exact xh.2
    · (set_option backward.isDefEq.respectTransparency false in
       let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
       let q3 := rexp (-j)
       have q4 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre D 1 Cash.Proof.eps)
       have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q4) rfl
       have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q3) (@Cash.Proof.normAtom ℝ q2 D) q5
       let q7 := Cash.Proof.pre y 1 Cash.Proof.eps
       have q8 := @Cash.Proof.cLeaf ℝ q2 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 y) q8
       have q10 := Cash.Proof.normSub _ _ _ _ _ q6 q9 (@Cash.Proof.aj ℝ _ _ _)
       have q11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 (LE.le.trans (And.right yh) hY)
       have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
       have q13 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 Cash.Proof.eps))
       have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 C) q12 q13
       have q15 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q14 hc
       have q16 := Cash.Proof.preR C _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q7)
       have q17 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q16 rfl
       let q18 := Cash.Proof.pre q3 1 (Cash.Proof.pre D 1 Cash.Proof.eps)
       have q19 := Cash.Proof.preR C _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q18)
       have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
       let q21 := Cash.Proof.pre C 1 q18
       let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
       let q23 := Cash.Proof.pre C 1 q7
       let q24 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
       have q25 := Cash.Proof.mulL _ _ _ _ _ _ q20 q17 (@Cash.Proof.aj ℝ q2 q22 q24)
       have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
       have q27 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨10, 0, 0⟩) rfl) q26
       have q28 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
       have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 10) q28
       have q30 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
       have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 D) q29 q30
       have q32 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q31 hd
       have q33 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps))
       have q34 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q27 q32 (Cash.Proof.right0 _ _ _ _ _ q28 q33)
       have q35 := Cash.Proof.preB D _ _ _ 1 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
       have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
       have q37 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q34 q34 q36
       let q38 := Cash.Proof.pre D 2 Cash.Proof.eps
       have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q38) rfl
       have q40 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q37 (@Cash.Proof.hpos ℝ q2 (⟨4, 0, 0⟩) rfl) q39
       have q41 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨4, 0, 0⟩ q38)
       have q42 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q40 q41
       have q43 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q2 D)
       have q44 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q38) rfl
       have q45 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 2) (Cash.Proof.powDouble _ _ _ _ q43 q36) q44
       have q46 := @Cash.Proof.cLeaf ℝ q2 q38 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       let q47 := Cash.Proof.pre i 1 Cash.Proof.eps
       have q48 := @Cash.Proof.cLeaf ℝ q2 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q49 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 i) q48
       let q50 := Cash.Proof.pre j 1 Cash.Proof.eps
       have q51 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q50) (Cash.Proof.leaf ⟨0, 1, 0⟩ q47)
       have q52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 j) q49 q51
       let q53 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q50) (Cash.Proof.leaf ⟨0, 1, 0⟩ q47)
       have q54 := @Cash.Proof.ajs ℝ q2 q53 (Cash.Proof.leaf ⟨0, 2, 0⟩ q38)
       have q55 := Cash.Proof.normSub _ _ _ _ _ q52 (Cash.Proof.normNeg _ _ _ q45 q46) q54
       have q56 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q55 gap
       have q57 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q2 q38) rfl
       have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q50) rfl
       have q59 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q2 q47) rfl
       have q60 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨2, 0, 0⟩ q50) (Cash.Proof.leaf ⟨0, 2, 0⟩ q47)
       let q61 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q50) (Cash.Proof.leaf ⟨0, 2, 0⟩ q47)
       have q62 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 4, 0⟩ q38) q61
       have q63 := Cash.Proof.mulL _ _ _ _ _ _ q57 (Cash.Proof.mulL _ _ _ _ _ _ q58 q59 q60) q62
       have q64 := Cash.Proof.hmul _ _ _ _ _ q56 (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q63
       have q65 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q42 q64 (@Cash.Proof.right0 ℝ _ _ q61 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q38 _ _ rfl) (@Cash.Proof.azr ℝ _ _))
         (@Cash.Proof.aj ℝ _ _ q61))
       have q66 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q50)
       have q67 := Cash.Proof.preL C _ _ _ 1 (Cash.Proof.preL q3 _ _ _ 1 q66)
       have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q67 rfl
       have q69 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q47)
       have q70 := Cash.Proof.preL C _ _ _ 1 (Cash.Proof.preL q3 _ _ _ 1 q69)
       have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q70 rfl
       have q72 := Cash.Proof.mulR _ _ _ _ _ _ q68 q71 (@Cash.Proof.ajs ℝ _ _ _)
       have q73 := Cash.Proof.preR j _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q7)
       have q74 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (Cash.Proof.preL C _ _ _ 1 q73) rfl
       have q75 := Cash.Proof.preR i _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q7)
       have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q75) rfl
       have q77 := Cash.Proof.mulR _ _ _ _ _ _ q74 q76 (@Cash.Proof.aj ℝ _ _ _)
       have q78 := Cash.Proof.mulL _ _ _ _ _ _ q72 q77 (@Cash.Proof.aj ℝ _ _ _)
       have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q21) (@Eq.refl Bool true)
       have q80 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q23) rfl
       let q81 := Cash.Proof.node q22 q24
       have q82 := @Cash.Proof.mulL ℝ _ q22 q24 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q22 q24 q81 q79 q80 (@Cash.Proof.aj ℝ q2 q22 q24)
       let q83 := Cash.Proof.pre C 1 (Cash.Proof.pre q3 1 (Cash.Proof.pre D 1 q47))
       let q84 := Cash.Proof.leaf ⟨0, 2, 0⟩ q83
       let q85 := Cash.Proof.pre C 1 (Cash.Proof.pre q3 1 (Cash.Proof.pre D 1 q50))
       let q86 := Cash.Proof.leaf ⟨2, 0, 0⟩ q85
       let q87 := Cash.Proof.pre C 1 (Cash.Proof.pre j 1 q7)
       let q88 := Cash.Proof.pre C 1 (Cash.Proof.pre i 1 q7)
       have q89 := @Cash.Proof.ajs ℝ q2 q81 (Cash.Proof.node (Cash.Proof.node q84 q86) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ q87) (Cash.Proof.leaf ⟨2, 0, 0⟩ q88)))
       have q90 := Cash.Proof.hmul Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q11 q15 q25) q65 (Cash.Proof.mulR _ _ _ _ _ _ q82 q78 q89)
       have q91 := Cash.Proof.preL C _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q7)
       have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q91 rfl
       have q93 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 C) (@Cash.Proof.normAtom ℝ q2 y) q92
       have q94 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q50) rfl
       have q95 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q2 q47) rfl
       have q96 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q97 := @Cash.Proof.normMul ℝ _ 2 (j - i) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q53 q61 (@Cash.Proof.normNat ℝ q2 2) q52 (Cash.Proof.mulR _ _ _ _ _ _ q94 q95 q60)
       have q98 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q61
       have q99 := @Cash.Proof.normAdd ℝ _ 1 (2 * (j - i)) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q61 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q61) (@Cash.Proof.normOne ℝ q2) q97 q98
       have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q23) rfl
       have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q73) rfl
       have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (Cash.Proof.preL C _ _ _ 1 q75) rfl
       have q103 := Cash.Proof.mulR _ _ _ _ _ _ q101 q102 (@Cash.Proof.aj ℝ _ _ _)
       have q104 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q23) (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q87) (Cash.Proof.leaf ⟨0, 2, 0⟩ q88))
       have q105 := Cash.Proof.normMul _ _ _ _ _ q93 q99 (Cash.Proof.mulR _ _ _ _ _ _ q100 q103 q104)
       have q106 := Cash.Proof.preL C _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q18)
       have q107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q106 rfl
       have q108 := @Cash.Proof.normMul ℝ _ C (q3 * D) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) q22 (@Cash.Proof.normAtom ℝ q2 C) q6 q107
       have q109 := Cash.Proof.normMul _ _ _ _ _ q108 q99 (@Cash.Proof.mulR ℝ _ _ q61 q22 q22 _ _ q79 q72 (@Cash.Proof.ajs ℝ _ q22 _))
       have q110 := @Cash.Proof.cLeaf ℝ q2 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q111 := @Cash.Proof.cLeaf ℝ q2 q83 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q112 := @Cash.Proof.cLeaf ℝ q2 q85 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q113 := @Cash.Proof.both ℝ _ q84 q86 (Cash.Proof.leaf ⟨2, 0, 0⟩ q83) (Cash.Proof.leaf ⟨0, 2, 0⟩ q85) Cash.Proof.z Cash.Proof.z Cash.Proof.z q111 q112 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
       have q114 := Cash.Proof.both _ _ _ _ _ _ _ q113 q110 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
       have q115 := Cash.Proof.normSub _ _ _ _ _ q105 (Cash.Proof.normNeg _ _ _ q109 q114) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
       have q117 := @Cash.Proof.cLeaf ℝ q2 q87 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q118 := @Cash.Proof.cLeaf ℝ q2 q88 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q119 := Cash.Proof.both _ _ _ _ _ _ _ q117 q118 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
       have q120 := Cash.Proof.both _ _ _ _ _ _ _ q113 q119 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
       have q121 := @Cash.Proof.cLeaf ℝ q2 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q122 := Cash.Proof.both _ _ _ _ _ _ _ q110 q121 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
       have q123 := Cash.Proof.both _ _ _ _ _ _ _ q120 q122 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
       have q125 := fun (q1 : ¬C * y * (1 + t) ≤ r) => have q116 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q115 (Cash.Proof.negLE _ _ _ q1) :); have q124 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q90 q116 q123 :);
         (Cash.Proof.hfalse q124 :)
       exact Classical.byContradiction q125)
  have all : |corners X Y f| ≤ 4*r := by
    have x1 := Set.left_mem_Icc.mpr (vu X).le
    have x2 := Set.right_mem_Icc.mpr (vu X).le
    have y1 := Set.left_mem_Icc.mpr (vu Y).le
    have y2 := Set.right_mem_Icc.mpr (vu Y).le
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q5 := f (u X) (u Y)
     let q6 := f (v X) (u Y)
     let q7 := f (u X) (v Y)
     let q8 := f (v X) (v Y)
     let q9 := q5 - q6 - q7 + q8
     let q10 := |q9|
     let q11 := Cash.Proof.pre q6 1 Cash.Proof.eps
     have q12 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q6) q12
     let q14 := Cash.Proof.pre q5 1 Cash.Proof.eps
     let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
     let q16 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
     have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q5) q13 (@Cash.Proof.ajs ℝ q4 q15 q16)
     let q18 := Cash.Proof.pre q7 1 Cash.Proof.eps
     have q19 := @Cash.Proof.cLeaf ℝ q4 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q7) q19
     let q21 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
     let q22 := Cash.Proof.node q16 q21
     have q23 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q16 q21) (@Cash.Proof.aj ℝ q4 q22 q15)
     have q24 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q17 q20 q23) (@Cash.Proof.normAtom ℝ q4 q8) (@Cash.Proof.ajs ℝ _ _ _)
     let q25 := |q9|
     let q26 := Cash.Proof.pre q25 1 Cash.Proof.eps
     have q27 := @Cash.Proof.cLeaf ℝ q4 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q25) q27
     let q29 := Cash.Proof.pre q8 1 Cash.Proof.eps
     let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
     let q31 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
     let q32 := Cash.Proof.node q30 q31
     let q33 := Cash.Proof.node q22 q15
     have q34 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q30 q31) (@Cash.Proof.aj ℝ q4 q32 q33)
     have q36 := fun (q3 : q10 = q9) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q24 q28 q34) q3
     have q38 := @Cash.Proof.cLeaf ℝ q4 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q39 := @Cash.Proof.cLeaf ℝ q4 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q40 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q41 := @Cash.Proof.cLeaf ℝ q4 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q42 := Cash.Proof.both _ _ _ _ _ _ _ q40 q41 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q43 := Cash.Proof.both _ _ _ _ _ _ _ q42 q39 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q44 := Cash.Proof.both _ _ _ _ _ _ _ q38 q43 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q45 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q24 q44) q28 (@Cash.Proof.left0 ℝ _ _ _ q31 _ _ (@Cash.Proof.aj ℝ _ _ q31) (@Cash.Proof.aj ℝ _ _ _))
     have q47 := fun (q37 : q10 = -q9) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q45 q37
     have q48 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 q9))
     have q50 := And.left (And.right (@Cash.Rules.abs_rule ℝ q4 q8))
     have q51 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q8 _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ q8 q30 _ (@Cash.Proof.normAtom ℝ q4 q8) q38) (@Cash.Proof.aj ℝ _ _ _)) q50
     let q52 := Cash.Proof.pre |q8| 1 Cash.Proof.eps
     have q53 := @Cash.Proof.cLeaf ℝ q4 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q54 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|q8|)) q53
     let q55 := Cash.Proof.pre r 1 Cash.Proof.eps
     let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
     let q57 := Cash.Proof.leaf ⟨0, 1, 0⟩ q52
     have q58 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 r) q54 (@Cash.Proof.ajs ℝ q4 q56 q57)
     have q59 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q58 (cost _ _ x1 y1)
     have q60 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 q6))
     have q61 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ q16 _ q13 q40) (@Cash.Proof.ajs ℝ _ _ _)) (And.left q60)
     let q62 := Cash.Proof.pre |q5| 1 Cash.Proof.eps
     have q63 := @Cash.Proof.cLeaf ℝ q4 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q64 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|q5|)) q63
     let q65 := Cash.Proof.leaf ⟨0, 1, 0⟩ q62
     have q66 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 r) q64 (@Cash.Proof.ajs ℝ q4 q56 q65)
     have q67 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q66 (cost _ _ x2 y2)
     have q68 := Cash.Proof.hadd _ _ _ _ _ q61 q67 (@Cash.Proof.right1 ℝ _ q65 q56 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q56 _ _ (@Cash.Proof.ajs ℝ _ _ q56) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q65 _))
     have q69 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q55) rfl
     have q70 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 4) (@Cash.Proof.normAtom ℝ q4 r) q69
     have q71 := @Cash.Proof.cLeaf ℝ q4 q55 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q72 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q25) (Cash.Proof.normNeg _ _ _ q70 q71) (@Cash.Proof.aj ℝ _ _ _)
     let q74 := Cash.Proof.leaf ⟨1, 0, 0⟩ q26
     have q75 := @Cash.Proof.aLeaf ℝ q4 q55 (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 3, 0⟩) rfl
     let q76 := Cash.Proof.leaf ⟨0, 3, 0⟩ q55
     let q77 := Cash.Proof.pre |q6| 1 Cash.Proof.eps
     let q78 := Cash.Proof.leaf ⟨1, 0, 0⟩ q77
     have q79 := Cash.Proof.left0 _ _ _ _ _ q75 (@Cash.Proof.aj ℝ q4 q76 q78)
     let q80 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
     let q81 := Cash.Proof.node q76 q78
     have q82 := Cash.Proof.left1 _ _ _ _ _ q79 (@Cash.Proof.aj ℝ q4 q80 q81)
     let q83 := Cash.Proof.node q65 q74
     have q84 := @Cash.Proof.aj ℝ q4 q83 (Cash.Proof.node q80 q81)
     have q85 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q65 q74) q82 q84
     have q87 := @Cash.Proof.aLeaf ℝ q4 q55 (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 2, 0⟩) rfl
     let q88 := Cash.Proof.leaf ⟨0, 2, 0⟩ q55
     let q89 := Cash.Proof.node q88 q78
     have q90 := @Cash.Proof.right0 ℝ _ q76 q78 q56 q88 q89 q87 (@Cash.Proof.aj ℝ q4 q88 q78)
     have q91 := Cash.Proof.right1 _ _ _ _ _ q90 (@Cash.Proof.aj ℝ q4 q80 q89)
     let q92 := Cash.Proof.node q57 q83
     let q93 := Cash.Proof.node q80 q89
     have q94 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q57 q83) q91 (@Cash.Proof.aj ℝ q4 q92 q93)
     have q96 := And.left (And.right (@Cash.Rules.abs_rule ℝ q4 q5))
     have q97 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q5 _ _ _ (@Cash.Proof.normAtom ℝ q4 (|q5|)) (@Cash.Proof.normNeg ℝ _ q5 q15 _ (@Cash.Proof.normAtom ℝ q4 q5) q39) (@Cash.Proof.aj ℝ _ _ _)) q96
     have q98 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 q7))
     have q99 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ q21 _ q20 q41) (@Cash.Proof.ajs ℝ _ _ _)) (And.left q98)
     have q100 := @Cash.Proof.cLeaf ℝ q4 q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q101 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|q6|)) q100
     let q102 := Cash.Proof.leaf ⟨0, 1, 0⟩ q77
     have q103 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 r) q101 (@Cash.Proof.aj ℝ q4 q56 q102)
     have q104 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q103 (cost _ _ x1 y2)
     let q105 := Cash.Proof.pre |q7| 1 Cash.Proof.eps
     have q106 := @Cash.Proof.cLeaf ℝ q4 q105 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q107 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|q7|)) q106
     let q108 := Cash.Proof.leaf ⟨0, 1, 0⟩ q105
     have q109 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 r) q107 (@Cash.Proof.aj ℝ q4 q56 q108)
     have q110 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q109 (cost _ _ x2 y1)
     have q111 := @Cash.Proof.aLeaf ℝ q4 q55 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     let q112 := Cash.Proof.leaf ⟨2, 0, 0⟩ q55
     let q113 := Cash.Proof.node q102 q108
     have q114 := Cash.Proof.both _ _ _ _ _ _ _ q111 (@Cash.Proof.aj ℝ q4 q102 q108) (@Cash.Proof.aj ℝ q4 q112 q113)
     let q116 := Cash.Proof.leaf ⟨1, 0, 0⟩ q105
     have q117 := @Cash.Proof.right1 ℝ _ q102 q108 q116 Cash.Proof.z q102 q106 (@Cash.Proof.azr ℝ q4 q102)
     have q118 := Cash.Proof.right1 _ _ _ _ _ q117 (@Cash.Proof.aj ℝ q4 q112 q102)
     let q119 := Cash.Proof.node q112 q102
     have q120 := Cash.Proof.right1 _ _ _ _ _ q118 (@Cash.Proof.aj ℝ q4 q15 q119)
     let q121 := Cash.Proof.leaf ⟨1, 0, 0⟩ q18
     have q122 := @Cash.Proof.right1 ℝ _ q16 q21 q121 Cash.Proof.z q16 q19 (@Cash.Proof.azr ℝ q4 q16)
     let q123 := Cash.Proof.node q15 q119
     have q124 := Cash.Proof.both _ _ _ _ _ _ _ q122 q120 (@Cash.Proof.aj ℝ q4 q16 q123)
     have q125 := @Cash.Proof.aj ℝ q4 q32 (Cash.Proof.node q16 q123)
     let q127 := Cash.Proof.leaf ⟨1, 0, 0⟩ q62
     let q128 := Cash.Proof.node q30 q127
     have q129 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q127 q30) (@Cash.Proof.aj ℝ q4 q128 q31)
     have q130 := @Cash.Proof.cLeaf ℝ q4 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q131 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
     have q132 := @Cash.Proof.right0 ℝ _ q15 q119 q131 Cash.Proof.z q119 q130 (@Cash.Proof.azl ℝ q4 q119)
     have q133 := Cash.Proof.right1 _ _ _ _ _ q132 (@Cash.Proof.aj ℝ q4 q16 q119)
     let q134 := Cash.Proof.node q128 q31
     let q135 := Cash.Proof.node q16 q119
     have q136 := Cash.Proof.both _ _ _ _ _ _ _ q129 q133 (@Cash.Proof.aj ℝ q4 q134 q135)
     have q138 := @Cash.Proof.cLeaf ℝ q4 q62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q139 := @Cash.Proof.right1 ℝ _ q30 q127 q65 Cash.Proof.z q30 q138 (@Cash.Proof.azr ℝ q4 q30)
     have q140 := @Cash.Proof.both ℝ _ q65 q74 q128 q31 q30 Cash.Proof.z q30 q139 q27 (@Cash.Proof.azr ℝ q4 q30)
     let q141 := Cash.Proof.node q57 q30
     have q142 := @Cash.Proof.left1 ℝ _ q57 q83 q134 q30 q141 q140 (@Cash.Proof.aj ℝ q4 q57 q30)
     have q143 := @Cash.Proof.cLeaf ℝ q4 q55 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q144 := Cash.Proof.both _ _ _ _ _ _ _ q143 q100 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q145 := @Cash.Proof.both ℝ _ q80 q89 q16 q119 Cash.Proof.z Cash.Proof.z Cash.Proof.z q12 q144 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q146 := @Cash.Proof.both ℝ _ q92 q93 q134 q135 q141 Cash.Proof.z q141 q142 q145 (@Cash.Proof.azr ℝ q4 q141)
     let q151 := Cash.Proof.leaf ⟨0, 1, 0⟩ q29
     let q152 := Cash.Proof.node q151 q31
     have q153 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 q8))
     have q154 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q8) q38
     have q155 := @Cash.Proof.cLeaf ℝ q4 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q156 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q52) q30
     have q157 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|q8|)) (Cash.Proof.normNeg _ _ _ q154 q155) q156
     have q158 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q157 (And.left q153)
     have q159 := And.left (And.right (@Cash.Rules.abs_rule ℝ q4 q6))
     have q160 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q6 q78 q16 _ (@Cash.Proof.normAtom ℝ q4 (|q6|)) q13 (@Cash.Proof.ajs ℝ _ q78 q16)) q159
     have q161 := Cash.Proof.hadd _ _ _ _ _ q160 q67 (@Cash.Proof.right1 ℝ _ q65 q56 _ _ _ (@Cash.Proof.left1 ℝ _ q16 q78 q56 _ _ (@Cash.Proof.ajs ℝ _ q78 q56) (@Cash.Proof.aj ℝ _ q16 _)) (@Cash.Proof.aj ℝ _ q65 _))
     have q164 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 q5))
     have q165 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q127 q15 _ (@Cash.Proof.normAtom ℝ q4 (|q5|)) (@Cash.Proof.normNeg ℝ _ _ q131 q15 (@Cash.Proof.normNeg ℝ _ q5 q15 q131
       (@Cash.Proof.normAtom ℝ q4 q5) q39) q130) (@Cash.Proof.aj ℝ _ q127 q15)) (And.left q164)
     have q166 := And.left (And.right (@Cash.Rules.abs_rule ℝ q4 q7))
     have q167 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q7 q116 q21 _ (@Cash.Proof.normAtom ℝ q4 (|q7|)) q20 (@Cash.Proof.ajs ℝ _ q116 q21)) q166
     have q169 := @Cash.Proof.right1 ℝ _ q80 q121 q21 Cash.Proof.z q80 q41 (@Cash.Proof.azr ℝ q4 q80)
     let q170 := Cash.Proof.node q131 q119
     have q171 := @Cash.Proof.right1 ℝ _ q131 (Cash.Proof.node q112 q113) q116 q119 q170 q118 (@Cash.Proof.aj ℝ q4 q131 q119)
     have q172 := Cash.Proof.both _ _ _ _ _ _ _ q169 q171 (@Cash.Proof.aj ℝ q4 q80 q170)
     have q173 := @Cash.Proof.aj ℝ q4 q152 (Cash.Proof.node q80 q170)
     have q176 := @Cash.Proof.right1 ℝ _ q151 q127 q65 Cash.Proof.z q151 q138 (@Cash.Proof.azr ℝ q4 q151)
     have q177 := @Cash.Proof.both ℝ _ q65 q74 (Cash.Proof.node q151 q127) q31 q151 Cash.Proof.z q151 q176 q27 (@Cash.Proof.azr ℝ q4 q151)
     have q178 := Cash.Proof.left1 _ _ _ _ _ q177 (@Cash.Proof.aj ℝ q4 q57 q151)
     have q179 := Cash.Proof.both _ _ _ _ _ _ _ q40 q144 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q180 := Cash.Proof.both _ _ _ _ _ _ _ q178 q179 (@Cash.Proof.azr ℝ _ _)
     have q185 := fun (q1 : ¬|corners X Y f| ≤ 4 * r) => have q73 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q72 (Cash.Proof.negLE _ _ _ q1) :); have q86 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q68 q73 q85 :);
       have q95 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q59 q86 q94 :); have q149 := (fun (q49 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q32 q33)) => have q115 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q49
       (Cash.Proof.hadd _ _ _ _ _ q104 q110 q114) (@Cash.Proof.left1 ℝ _ q32 q33 _ _ _ (@Cash.Proof.left1 ℝ _ q22 q15 _ _ _ (@Cash.Proof.aj ℝ _ q15 _) (@Cash.Proof.aj ℝ _ q22 _)) (@Cash.Proof.aj ℝ _ q32 _)) :);
       have q126 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q99 q115 (Cash.Proof.right1 _ _ _ _ _ q124 q125) :); have q137 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q97 q126 q136 :);
       have q147 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q95 q137 q146 :); have q148 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q51 q147 (@Cash.Proof.both ℝ _ _ _ q57 q30 _ _ _ q53
       (@Cash.Proof.cLeaf ℝ _ q29 _ _ rfl) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q148 :) :); have q162 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q161 q73 (@Cash.Proof.both ℝ _ q65 _ q74 _ q83 _ _
       (@Cash.Proof.aj ℝ q4 q65 q74) (@Cash.Proof.left1 ℝ _ q16 _ _ q81 _ q79 (@Cash.Proof.aj ℝ _ q16 q81)) (@Cash.Proof.aj ℝ _ q83 _)) :); have q163 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q59 q162
       (@Cash.Proof.both ℝ _ q57 q56 q83 _ q92 _ _ (@Cash.Proof.aj ℝ q4 q57 q83) (@Cash.Proof.right1 ℝ _ q16 q81 q56 q89 _ q90 (@Cash.Proof.aj ℝ _ q16 q89)) (@Cash.Proof.aj ℝ _ q92 _)) :); have q183 := (fun
       (q150 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q152 (Cash.Proof.node (Cash.Proof.node q80 q121) q131))) => have q168 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q150 (Cash.Proof.hadd _ _ _ _ _ q104 q110 q114)
       (@Cash.Proof.left1 ℝ _ q152 _ _ _ _ (@Cash.Proof.left1 ℝ _ _ q131 _ _ _ (@Cash.Proof.aj ℝ _ q131 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q152 _)) :); have q174 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q167 q168
       (Cash.Proof.right1 _ _ _ _ _ q172 q173) :); have q175 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q165 q174 (@Cash.Proof.both ℝ _ q127 q15 q152 _ _ _ _ (@Cash.Proof.right0 ℝ _ q151 q31 q127 _ _ (@Cash.Proof.ajs ℝ _ q127 q151)
       (@Cash.Proof.aj ℝ _ _ q31)) (@Cash.Proof.right1 ℝ _ q80 q170 q15 q119 _ (@Cash.Proof.right0 ℝ _ q131 q119 q15 _ q119 q39 (@Cash.Proof.azl ℝ q4 q119)) (@Cash.Proof.aj ℝ _ q80 q119)) (@Cash.Proof.aj ℝ _ _ _)) :);
       have q181 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q163 q175 q180 :); have q182 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q158 q181 (@Cash.Proof.both ℝ _ _ q30 q57 q151 _ _ _ q53 q38
       (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q182 :) :); (Or.elim (Or.imp q36 q47 (And.right q48)) q149 q183 :)
     exact Classical.byContradiction q185)
  rw [kernel, traceDue, ← mul_sub, ← corners_blemish K L X Y j t]
  have pp := mul_pos (exp_pos (i/2)) (exp_pos (j/2))
  rw [abs_mul,abs_of_pos pp]
  apply (mul_le_mul_of_nonneg_left all pp.le).trans
  rw [show -(j-i)/2 = i/2+j/2 + -j by (set_option backward.isDefEq.respectTransparency false in
                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                       let q3 := -(j - i) / 2
                                       let q4 := i / 2 + j / 2 + -j
                                       let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                       have q7 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                       have q8 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q6 2) q7
                                       have q9 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre i 1 Cash.Proof.eps)
                                       have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q9 rfl
                                       have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 i) q8 q10
                                       have q12 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre j 1 Cash.Proof.eps)
                                       have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q12 rfl
                                       have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 j) q8 q13
                                       have q15 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre i 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre j 1 Cash.Proof.eps))
                                       have q16 := Cash.Proof.normAdd _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 i 2) q11) (Eq.trans (@Cash.Rules.div_rule ℝ q6 j 2) q14) q15
                                       have q17 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre j 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 j) q17
                                       have q19 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre j 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
                                       have q20 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre i 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre j 1 Cash.Proof.eps))
                                       have q21 := Cash.Proof.normAdd _ _ _ _ _ q16 q18 (Cash.Proof.left1 _ _ _ _ _ q19 q20)
                                       have q22 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre i 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q23 := Cash.Proof.both _ _ _ _ _ _ _ q22 q17 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                       have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ j i _ _ _ (@Cash.Proof.normAtom ℝ q6 j) (@Cash.Proof.normNeg ℝ _ i _ _ (@Cash.Proof.normAtom ℝ q6 i) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
                                         (@Cash.Proof.ajs ℝ _ _ _)) q23
                                       have q25 := Cash.Proof.normMul _ _ _ _ _ q24 q8 (@Cash.Proof.mulL ℝ _ _ _ _ _ _ _ q10 (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q12 rfl) q20)
                                       have q26 := Eq.trans (@Cash.Rules.div_rule ℝ q6 (-(j - i)) 2) q25
                                       have q27 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre i 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                       have q28 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre j 1 Cash.Proof.eps) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                       have q29 := Cash.Proof.both _ _ _ _ _ _ _ q27 q28 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                       have q30 := Cash.Proof.normSub _ _ _ _ _ q21 (Cash.Proof.normNeg _ _ _ q26 q29) q29
                                       have q31 := fun (q5 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q4) => Cash.Proof.certify _ _ _ _ q30 q5
                                       have q34 := fun (q32 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q3) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q3 q4 _ _ _ q26 (@Cash.Proof.normNeg ℝ _ q4 _ _ q21 q29) q29) q32
                                       have q36 := @Cash.Proof.mzl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                       have q37 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q6) q36
                                       have q39 := fun (q35 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q38 := (Cash.Proof.hadd _ _ _ _ _ q35 q37 (@Cash.Proof.azl ℝ q6 Cash.Proof.z) :); (Cash.Proof.hfalse q38 :)
                                       have q42 := fun (q1 : ¬q3 = q4) => have q40 := (Or.resolve_left (Or.imp q31 q34 (Cash.Proof.neCases _ _ _ q1)) q39 :); have q41 := (Cash.Proof.hadd _ _ _ _ _ q40 (@Cash.Proof.hz ℝ q6)
                                         (@Cash.Proof.azl ℝ q6 Cash.Proof.z) :); (Cash.Proof.hfalse q41 :)
                                       exact Classical.byContradiction q42),exp_add,exp_add]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := rexp (i / 2)
   let q4 := rexp (j / 2)
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let q6 := rexp (-j)
   let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q8 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre q4 1 Cash.Proof.eps)
   have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q8) rfl
   have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) (@Cash.Proof.normAtom ℝ q7 q4) q9
   let q11 := Cash.Proof.pre q6 1 Cash.Proof.eps
   have q12 := Cash.Proof.preR D _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q11)
   have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
   have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q6) (@Cash.Proof.normAtom ℝ q7 D) q13
   have q15 := Cash.Proof.preL C _ _ _ 1 (@Cash.Proof.epsL ℝ q7 (Cash.Proof.pre D 1 q11))
   have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
   have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 C) q14 q16
   let q18 := Cash.Proof.pre i 1 Cash.Proof.eps
   have q19 := @Cash.Proof.cLeaf ℝ q7 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 i) q19
   have q21 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre j 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q18)
   have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 j) q20 q21
   have q23 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre j 1 Cash.Proof.eps)
   have q24 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q23 rfl
   have q25 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q7 q18) rfl
   have q26 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre j 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ q18)
   have q27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 2) q22 (Cash.Proof.mulR _ _ _ _ _ _ q24 q25 q26)
   have q28 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q7) q27 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q29 := Cash.Proof.preL D _ _ _ 1 (Cash.Proof.preL q6 _ _ _ 1 q23)
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q29) (@Eq.refl Bool true)
   let q31 := Cash.Proof.pre C 1 (Cash.Proof.pre D 1 q11)
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q31) (@Eq.refl Bool true)
   let q33 := Cash.Proof.pre q6 1 (Cash.Proof.pre j 1 Cash.Proof.eps)
   let q34 := Cash.Proof.pre C 1 (Cash.Proof.pre D 1 q33)
   have q35 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) (Cash.Proof.leaf ⟨2, 0, 0⟩ q34)
   have q36 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q18)
   have q37 := Cash.Proof.preL C _ _ _ 1 (Cash.Proof.preL D _ _ _ 1 q36)
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q37 (@Eq.refl Bool true)
   have q39 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q32 q30 q35) q38 (@Cash.Proof.aj ℝ _ _ _)
   have q40 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q31) (@Eq.refl Bool true)
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q34) (@Eq.refl Bool true)
   let q42 := Cash.Proof.leaf ⟨4, 0, 0⟩ q31
   let q43 := Cash.Proof.leaf ⟨8, 0, 0⟩ q34
   have q44 := Cash.Proof.mulR _ _ _ _ _ _ q40 q41 (@Cash.Proof.aj ℝ q7 q42 q43)
   let q45 := Cash.Proof.pre q6 1 q18
   let q46 := Cash.Proof.pre C 1 (Cash.Proof.pre D 1 q45)
   have q47 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsL ℝ q7 q46) (@Eq.refl Bool true)
   have q48 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q42 q43) (Cash.Proof.leaf ⟨0, 8, 0⟩ q46)
   have q49 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 4) (Cash.Proof.normMul _ _ _ _ _ q17 q28 q39) (Cash.Proof.mulR _ _ _ _ _ _ q44 q47 q48)
   have q50 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q11)
   have q51 := Cash.Proof.preR D _ _ _ 1 (Cash.Proof.preL q3 _ _ _ 1 q50)
   have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (Cash.Proof.preR C _ _ _ 1 q51) rfl
   have q53 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q33)
   have q54 := Cash.Proof.preR D _ _ _ 1 (Cash.Proof.preL q3 _ _ _ 1 q53)
   have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (Cash.Proof.preR C _ _ _ 1 q54) rfl
   have q56 := Cash.Proof.mulR _ _ _ _ _ _ q52 q55 (@Cash.Proof.ajs ℝ _ _ _)
   have q57 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q45)
   have q58 := Cash.Proof.preR D _ _ _ 1 (Cash.Proof.preL q3 _ _ _ 1 q57)
   have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (Cash.Proof.preR C _ _ _ 1 q58) rfl
   have q60 := Cash.Proof.mulR _ _ _ _ _ _ q56 q59 (@Cash.Proof.ajs ℝ _ _ _)
   have q61 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre C 1 Cash.Proof.eps)
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q61 rfl
   have q63 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 4) (@Cash.Proof.normAtom ℝ q7 C) q62
   have q64 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre D 1 Cash.Proof.eps)
   have q65 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q64) rfl
   have q66 := Cash.Proof.normMul _ _ _ _ _ q63 (@Cash.Proof.normAtom ℝ q7 D) q65
   let q67 := Cash.Proof.pre q3 1 (Cash.Proof.pre q4 1 q11)
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q67) (@Eq.refl Bool true)
   have q69 := Cash.Proof.preL q4 _ _ _ 1 (Cash.Proof.preL q6 _ _ _ 1 q23)
   have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q69) (@Eq.refl Bool true)
   let q71 := Cash.Proof.leaf ⟨1, 0, 0⟩ q67
   let q72 := Cash.Proof.pre q3 1 (Cash.Proof.pre q4 1 q33)
   let q73 := Cash.Proof.leaf ⟨2, 0, 0⟩ q72
   have q74 := Cash.Proof.mulR _ _ _ _ _ _ q68 q70 (@Cash.Proof.ajs ℝ q7 q71 q73)
   have q75 := Cash.Proof.preL q3 _ _ _ 1 (Cash.Proof.preL q4 _ _ _ 1 q36)
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q75 (@Eq.refl Bool true)
   let q77 := Cash.Proof.pre q3 1 (Cash.Proof.pre q4 1 q45)
   have q78 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q73 q71) (Cash.Proof.leaf ⟨0, 2, 0⟩ q77)
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q50) rfl
   have q80 := Cash.Proof.normMul _ _ _ _ _ q10 (@Cash.Proof.normAtom ℝ q7 q6) q79
   have q81 := Cash.Proof.normMul _ _ _ _ _ q80 q28 (Cash.Proof.mulR _ _ _ _ _ _ q74 q76 q78)
   have q82 := @Cash.Proof.preL ℝ _ D Cash.Proof.eps q72 q72 1 (@Cash.Proof.epsL ℝ q7 q72)
   let q83 := Cash.Proof.pre D 1 q72
   have q84 := @Cash.Proof.preL ℝ _ C (Cash.Proof.pre D 1 Cash.Proof.eps) q72 q83 1 q82
   have q85 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q84 (@Eq.refl Bool true)
   have q86 := @Cash.Proof.preL ℝ _ D Cash.Proof.eps q67 q67 1 (@Cash.Proof.epsL ℝ q7 q67)
   let q87 := Cash.Proof.pre D 1 q67
   have q88 := @Cash.Proof.preL ℝ _ C (Cash.Proof.pre D 1 Cash.Proof.eps) q67 q87 1 q86
   have q89 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q88 (@Eq.refl Bool true)
   have q90 := Cash.Proof.mulR _ _ _ _ _ _ q85 q89 (@Cash.Proof.aj ℝ _ _ _)
   have q91 := @Cash.Proof.preL ℝ _ D Cash.Proof.eps q77 q77 1 (@Cash.Proof.epsL ℝ q7 q77)
   let q92 := Cash.Proof.pre D 1 q77
   have q93 := @Cash.Proof.preL ℝ _ C (Cash.Proof.pre D 1 Cash.Proof.eps) q77 q92 1 q91
   have q94 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 8, 0⟩) q93 (@Eq.refl Bool true)
   have q95 := Cash.Proof.mulR _ _ _ _ _ _ q90 q94 (@Cash.Proof.ajs ℝ _ _ _)
   have q96 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre C 1 q92) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
   have q97 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre C 1 q83) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q98 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre C 1 q87) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q99 := Cash.Proof.both _ _ _ _ _ _ _ q97 q98 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q100 := Cash.Proof.both _ _ _ _ _ _ _ q96 q99 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q101 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normMul _ _ _ _ _ q66 q81 q95) q100
   have q102 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q10 q49 q60) q101 q100
   have q105 := fun (q1 : ¬q3 * q4 * (4 * r) ≤ 4 * C * D * (q3 * q4 * q6 * (1 + 2 * (j - i)))) => have q103 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q102 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q104 := (Cash.Proof.hadd _ _ _ _ _ q103
     (@Cash.Proof.hz ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z) :); (Cash.Proof.hfalse q104 :)
   exact Classical.byContradiction q105)

lemma decays (C : ℝ) :
    Tendsto (fun r => C * (exp (-r/2) * (1+2*r))) atTop (nhds 0) := by
  have h := ((tendsto_exp_neg_atTop_nhds_zero.add
    ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 4)).const_mul C).comp
      (tendsto_id.atTop_div_const (by (set_option backward.isDefEq.respectTransparency false in
                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                       let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                       have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                       have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 2) q4
                                       have q6 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                       have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q5 q6
                                       have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q10 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q9
                                       have q11 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q13 := fun (q1 : @Not (@LT.lt ℝ _ 0 2)) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (Cash.Proof.negLT _ _ _ q1) :);
                                         have q12 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q10 q11 :); (Cash.Proof.hfalse q12 :)
                                       exact Classical.byContradiction q13) : (0:ℝ)<2))
  simp only [Function.comp_def,id_eq,pow_one,mul_zero,add_zero] at h
  apply h.congr
  intro r
  rw [neg_div]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := rexp (-(r / 2))
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let q5 := C * (q3 + 4 * (r / 2 * q3))
   let q6 := C * (rexp (-(r / 2)) * (1 + 2 * r))
   let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q9 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre r 1 Cash.Proof.eps)
   have q10 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q9 rfl
   have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 2) (@Cash.Proof.normAtom ℝ q8 r) q10
   have q12 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps))
   have q13 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) q11 q12
   have q14 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre q3 1 Cash.Proof.eps)
   have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 (@Eq.refl Bool true)
   have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q9) rfl
   have q17 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre q3 1 (Cash.Proof.pre r 1 Cash.Proof.eps)))
   have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q3) q13 (Cash.Proof.mulR _ _ _ _ _ _ q15 q16 q17)
   have q19 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre q3 1 (Cash.Proof.pre r 1 Cash.Proof.eps))
   have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q19) (@Eq.refl Bool true)
   have q21 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre q3 1 Cash.Proof.eps)
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q21) (@Eq.refl Bool true)
   have q23 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre C 1 (Cash.Proof.pre q3 1 (Cash.Proof.pre r 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 (Cash.Proof.pre q3 1 Cash.Proof.eps)))
   have q24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 C) q18 (Cash.Proof.mulR _ _ _ _ _ _ q20 q22 q23)
   have q25 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q26 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q8 2) q25
   have q27 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre r 1 Cash.Proof.eps)
   have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q27 rfl
   have q29 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 r) q26 q28
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (Cash.Proof.preR q3 _ _ _ 1 q27) rfl
   have q31 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q8 r 2) q29) (@Cash.Proof.normAtom ℝ q8 q3) q30
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) q19 rfl
   have q33 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 4) q31 q32
   have q34 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q3) q33 q17
   have q35 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 C) q34 (Cash.Proof.mulR _ _ _ _ _ _ q20 q22 q23)
   have q36 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre C 1 (Cash.Proof.pre q3 1 (Cash.Proof.pre r 1 Cash.Proof.eps))) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q37 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre C 1 (Cash.Proof.pre q3 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q38 := Cash.Proof.both _ _ _ _ _ _ _ q36 q37 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q39 := Cash.Proof.normSub _ _ _ _ _ q24 (Cash.Proof.normNeg _ _ _ q35 q38) q38
   have q40 := fun (q7 : Cash.Proof.cmp Cash.Proof.Kind.gt q5 q6) => Cash.Proof.certify _ _ _ _ q39 q7
   have q43 := fun (q41 : Cash.Proof.cmp Cash.Proof.Kind.gt q6 q5) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q5 q6 _ _ _ q35 (@Cash.Proof.normNeg ℝ _ q6 _ _ q24 q38) q38) q41
   have q45 := @Cash.Proof.mzl ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q46 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q8) q45
   have q48 := fun (q44 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q47 := (Cash.Proof.hadd _ _ _ _ _ q44 q46 (@Cash.Proof.azl ℝ q8 Cash.Proof.z) :); (Cash.Proof.hfalse q47 :)
   have q51 := fun (q1 : ¬q5 = q6) => have q49 := (Or.resolve_left (Or.imp q40 q43 (Cash.Proof.neCases _ _ _ q1)) q48 :); have q50 := (Cash.Proof.hadd _ _ _ _ _ q49 (@Cash.Proof.hz ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z) :);
     (Cash.Proof.hfalse q50 :)
   exact Classical.byContradiction q51)

lemma trace_small (D ε : ℝ) (hd : 10 ≤ D) (he : 0 < ε) :
    ∃ R : ℝ, ∀ {A B : Band} {i j : ℝ}, Shelf D A → Shelf D B →
      0 ≤ i → R ≤ j-i →
      |kernel K A B i j - traceDue K L A B i j| ≤ ε := by
  obtain ⟨C,_,h⟩ := trace_cost K L D hd
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (2*D^2)).and ((decays C).eventually (ge_mem_nhds he)))
  exact ⟨R, fun a b hi g => (h a b hi (hR _ g).1).trans (hR _ g).2⟩

end OAI.NumberTheory.RankCircuits.DES
