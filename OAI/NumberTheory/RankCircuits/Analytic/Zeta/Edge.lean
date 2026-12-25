-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Formula

/-! Edge nonvanishing by 3+4+1 argument. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta


open Complex Filter DirSeries
open scoped Topology

variable (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]

private def raw (s : ℂ) := exp (logits K s)

private lemma log_sum (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun q ↦ lc K q * Real.exp (-s.re * q.y) * Real.cos (s.im * q.y))
      (logits K s).re :=
  (Complex.hasSum_re (abs_lc K hs).hasSum).congr_fun (fun q ↦ by
    simp [term, Complex.exp_re, mul_assoc])

private lemma three (x : ℝ) (hx : 0 < x) (z : ℂ) (hz : z.re = 1) :
    1 ≤ ‖raw K (1+x)‖ ^ 3 * ‖raw K (z+x)‖ ^ 4 * ‖raw K (2*z-1+x)‖ := by
  have hp : 1 < 1 + x := by (set_option backward.isDefEq.respectTransparency false in
                             let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                             have q3 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q4 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
                             have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ x _ _ _ (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.normAtom ℝ _ x)
                               (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))) (Cash.Proof.right0 _ _ _ _ _ q3 q4)
                             have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                             have q8 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
                             have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 x) q7 q8
                             have q10 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q9 hx
                             have q11 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q13 := fun (q1 : ¬1 < 1 + x) => have q6 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q5 (Cash.Proof.negLT _ _ _ q1) :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q6 q10 q11) :)
                             exact Classical.byContradiction q13)
  have hz' : (2*z-1).re = 1 := by norm_num [hz]
  have h := (((log_sum K (1+x) (by simpa)).mul_left 3).add
    ((log_sum K (z+x) (by simpa [hz])).mul_left 4)).add
    (log_sum K (2*z-1+x) (by rwa [add_re, hz', ofReal_re]))
  simp only [raw, norm_exp, ← Real.exp_nat_mul, ← Real.exp_add,
    Real.one_le_exp_iff, Nat.cast_ofNat]
  refine hasSum_le ?_ hasSum_zero h
  intro q
  simp only [add_re, hz', hz, one_re, ofReal_re]
  simp
  rw [mul_assoc (2 : ℝ), Real.cos_two_mul]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1 _ _
   have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   let qq3 := lc K q
   let qq4 := Real.exp ((-x + -1) * PP.y q)
   let qq5 := qq3 * qq4
   have qq6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let qq7 := Real.cos (z.im * PP.y q)
   have qq8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let qq9 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have qq10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq9) (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)
   have qq11 := @Cash.Proof.azr ℝ qq9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 1 Cash.Proof.eps))
   have qq12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq9 qq3) qq10 qq11
   have qq13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq12 (@lc_nonneg K qqi1 q)
   let qq14 := Cash.Proof.pre qq4 1 Cash.Proof.eps
   have qq15 := @Cash.Proof.azr ℝ qq9 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq14)
   have qq16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq9 qq4) qq10 qq15
   have qq17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq16 (Real.exp_pos ((-x + -1) * PP.y q))
   have qq18 := @Cash.Proof.preL ℝ _ qq3 Cash.Proof.eps qq14 qq14 1 (@Cash.Proof.epsL ℝ qq9 qq14)
   have qq19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq18 (@Eq.refl Bool true)
   let qq20 := Cash.Proof.pre qq7 1 Cash.Proof.eps
   have qq21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq9 qq20) (@Eq.refl Bool true)
   have qq22 := Cash.Proof.preB qq7 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq9 Cash.Proof.eps)
   have qq23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq22 rfl
   let qq24 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq20
   let qq25 := Cash.Proof.pre qq7 2 Cash.Proof.eps
   let qq26 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq25
   have qq27 := Cash.Proof.mulR _ _ _ _ _ _ qq21 qq23 (@Cash.Proof.ajs ℝ qq9 qq24 qq26)
   have qq28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq9 Cash.Proof.eps) rfl
   have qq29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq9 qq20) (@Eq.refl Bool true)
   have qq30 := @Cash.Proof.aj ℝ qq9 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq24
   have qq31 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq24 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq24 (Cash.Proof.node (Cash.Proof.leaf
     ⟨1, 0, 0⟩ Cash.Proof.eps) qq24) qq28 qq29 qq30
   have qq32 := @Cash.Proof.aj ℝ qq9 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq26
   have qq33 := @Cash.Proof.aLeaf ℝ qq9 qq20 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq34 := @Cash.Proof.aj ℝ qq9 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq26) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq20)
   have qq35 := Cash.Proof.mulL _ _ _ _ _ _ qq31 qq27 (Cash.Proof.both _ _ _ _ _ _ _ qq32 qq33 qq34)
   have qq36 := @Cash.Proof.preL ℝ _ qq4 Cash.Proof.eps qq25 qq25 1 (@Cash.Proof.epsL ℝ qq9 qq25)
   have qq37 := @Cash.Proof.preL ℝ _ qq3 qq14 qq25 (Cash.Proof.pre qq4 1 qq25) 1 qq36
   have qq38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq37 (@Eq.refl Bool true)
   let qq39 := Cash.Proof.pre qq3 1 qq14
   have qq40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq9 qq39) (@Eq.refl Bool true)
   let qq41 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq39
   let qq42 := Cash.Proof.pre qq3 1 (Cash.Proof.pre qq4 1 qq25)
   let qq43 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq42
   have qq44 := Cash.Proof.mulR _ _ _ _ _ _ qq40 qq38 (@Cash.Proof.ajs ℝ qq9 qq41 qq43)
   have qq45 := Cash.Proof.preL qq4 _ _ _ 1 (@Cash.Proof.epsL ℝ qq9 qq20)
   have qq46 := @Cash.Proof.preL ℝ _ qq3 qq14 qq20 (Cash.Proof.pre qq4 1 qq20) 1 qq45
   have qq47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) qq46 (@Eq.refl Bool true)
   let qq48 := Cash.Proof.pre qq3 1 (Cash.Proof.pre qq4 1 qq20)
   have qq49 := @Cash.Proof.ajs ℝ qq9 (Cash.Proof.node qq43 qq41) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq48)
   have qq50 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq13 qq17 qq19) (Cash.Proof.hsq _ _ qq35) (Cash.Proof.mulR _ _ _ _ _ _ qq44 qq47 qq49)
   have qq51 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ qq9 qq39) (@Eq.refl Bool true)
   have qq52 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq9 qq3) (@Cash.Proof.normAtom ℝ qq9 qq4) qq19
   have qq53 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq9 3) qq52 qq51
   have qq54 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ qq9 qq48) (@Eq.refl Bool true)
   have qq55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq46 rfl
   have qq56 := @Cash.Proof.normMul ℝ _ qq5 qq7 qq41 qq24 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq48) qq52 (@Cash.Proof.normAtom ℝ qq9 qq7) qq55
   have qq57 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq9 4) qq56 qq54
   let qq58 := Cash.Proof.leaf ⟨4, 0, 0⟩ qq48
   have qq59 := @Cash.Proof.ajs ℝ qq9 (Cash.Proof.leaf ⟨3, 0, 0⟩ qq39) qq58
   have qq60 := @Cash.Proof.cLeaf ℝ qq9 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq61 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq9) qq60
   have qq62 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq9 qq7)
   have qq63 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq9 qq25) rfl
   have qq64 := @Cash.Proof.normMul ℝ _ 2 (Real.cos (z.im * PP.y q) ^ 2) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) qq26 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq25) (@Cash.Proof.normNat ℝ qq9 2) (Cash.Proof.powDouble _ _ _ _ qq62 qq23) qq63
   have qq65 := @Cash.Proof.ajs ℝ qq9 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq25) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have qq66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq9 qq39) rfl
   have qq67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) qq37 rfl
   let qq68 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq39
   let qq69 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq42
   have qq70 := Cash.Proof.mulR _ _ _ _ _ _ qq66 qq67 (@Cash.Proof.ajs ℝ qq9 qq68 qq69)
   have qq71 := Cash.Proof.normMul _ _ _ _ _ qq52 (Cash.Proof.normSub _ _ _ _ _ qq64 qq61 qq65) qq70
   have qq72 := @Cash.Proof.aLeaf ℝ qq9 qq39 (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) rfl
   let qq73 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq39
   have qq74 := Cash.Proof.right1 _ _ _ _ _ qq72 (@Cash.Proof.aj ℝ qq9 qq69 qq73)
   have qq75 := @Cash.Proof.aj ℝ qq9 qq58 (Cash.Proof.node qq69 qq73)
   have qq76 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ qq53 qq57 qq59) qq71 (Cash.Proof.left1 _ _ _ _ _ qq74 qq75)
   have qq77 := @Cash.Proof.cLeaf ℝ qq9 qq48 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have qq78 := @Cash.Proof.cLeaf ℝ qq9 qq42 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq79 := @Cash.Proof.cLeaf ℝ qq9 qq39 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq80 := @Cash.Proof.both ℝ _ qq69 qq73 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq42) (Cash.Proof.leaf ⟨0, 2, 0⟩ qq39) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq78 qq79 (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)
   have qq81 := Cash.Proof.both _ _ _ _ _ _ _ qq77 qq80 (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)
   have qq82 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq9) (Cash.Proof.normNeg _ _ _ qq76 qq81) (@Cash.Proof.azl ℝ _ _)
   have qq84 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ qq9 qq48) (@Eq.refl Bool true)
   have qq85 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq9 qq42) (@Eq.refl Bool true)
   have qq86 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq9 qq39) rfl
   let qq87 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq42
   have qq88 := Cash.Proof.mulL _ _ _ _ _ _ qq85 qq86 (@Cash.Proof.aj ℝ qq9 qq87 qq68)
   have qq89 := @Cash.Proof.aj ℝ qq9 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq48) (Cash.Proof.node qq87 qq68)
   have qq92 := fun (qq1 : ¬0 ≤ 3 * qq5 + 4 * (qq5 * qq7) + qq5 * (2 * Real.cos (z.im * PP.y q) ^ 2 - 1)) => have qq83 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq82 (@Cash.Proof.negLE ℝ _ _ _ qq1) :);
     have qq90 := (Cash.Proof.hmul _ _ _ _ _ qq83 (@Cash.Proof.hpos ℝ qq9 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq84 qq88 qq89) :); have qq91 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq50 qq90
     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq48 _ _ (@Eq.refl Bool true)) (@Cash.Proof.both ℝ _ qq43 qq41 qq87 qq68 _ _ _ (@Cash.Proof.cLeaf ℝ _ qq42 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ qq39 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)) (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)) :); (Cash.Proof.hfalse qq91 :)
   exact Classical.byContradiction qq92)

private def filled (s : ℂ) := xi K s / regular K s

private lemma filled_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (filled K) s :=
  (xi_entire K s).div (regular_jet K hs).hd.differentiableAt (regular_jet K hs).nz

private lemma filled_val {s : ℂ} (hs : 1 < s.re) :
    filled K s = (s-1) * raw K s := by
  rw [filled, formula K hs, form, mul_assoc,
    mul_div_cancel_left₀ _ (regular_jet K (by (set_option backward.isDefEq.respectTransparency false in
                                               let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                               let q3 := Cash.Proof.pre s.re 1 Cash.Proof.eps
                                               have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 s.re) q4
                                               have q6 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                                               have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q5 q6
                                               have q9 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q9
                                               have q11 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                               have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 s.re) q10 q11
                                               have q13 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 hs
                                               have q14 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                                               have q15 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q13 (Cash.Proof.right0 _ _ _ _ _ q9 q14)
                                               have q16 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q18 := fun (q1 : ¬0 < s.re) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (Cash.Proof.negLT _ _ _ q1) :);
                                                 have q17 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q15 q16 :); (Cash.Proof.hfalse q17 :)
                                               exact Classical.byContradiction q18))).nz]
  rfl

lemma edge_nonzero {z : ℂ} (hz : z.re = 1) : xi K z ≠ 0 := by
  intro hz0
  let w := 2*z-1
  have hw : w.re = 1 := by norm_num [w,hz]
  have hn : z-1 ≠ 0 := by
    intro e
    rw [sub_eq_zero.mp e, xi_one] at hz0
    exact (pole_positive K).ne' (by exact_mod_cast hz0)
  have hn' : w-1 ≠ 0 := by
    rw [show w-1 = 2*(z-1) by unfold w; ring]
    exact mul_ne_zero (by norm_num) hn
  have ht : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht' : Tendsto ofReal (𝓝[>] 0) (𝓝 0) := by simpa using ht.ofReal
  have ht'' : Tendsto ofReal (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht', ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact ofReal_ne_zero.mpr hx.ne'
  have ha (u : ℂ) : Tendsto (fun x : ℝ ↦ u+x) (𝓝[>] 0) (𝓝 u) :=
    by simpa using ht'.const_add u
  have slope := hasDerivAt_iff_tendsto_slope_zero.mp
    (filled_diff K (s := z) (by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                 let q3 := Cash.Proof.pre z.re 1 Cash.Proof.eps
                                 have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 z.re) q4
                                 have q6 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                                 have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q5 q6
                                 have q9 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normOne ℝ _) q5 (@Cash.Proof.aj ℝ _ _ _)) hz
                                 have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                 have q11 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q3) rfl
                                 have q12 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                                 have q13 := Cash.Proof.heqMul _ _ _ q9 (Cash.Proof.mulL _ _ _ _ _ _ q10 q11 q12)
                                 have q14 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q15 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                                 have q16 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q13 (Cash.Proof.right0 _ _ _ _ _ q14 q15)
                                 have q17 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q19 := fun (q1 : ¬0 < z.re) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (Cash.Proof.negLT _ _ _ q1) :); have q18 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q16 q17 :);
                                   (Cash.Proof.hfalse q18 :)
                                 exact Classical.byContradiction q19))).hasDerivAt
  simp only [show filled K z = 0 by simp [filled,hz0], sub_zero, smul_eq_mul] at slope
  have left := (((ha z).sub_const 1).norm.pow 4).mul ((ha w).sub_const 1).norm
  have hb (u : ℂ) (hu : 0 < u.re) :=
    ((filled_diff K hu).continuousAt.tendsto.comp (ha u)).norm
  have right := ht.mul ((((hb 1 (by simp)).pow 3).mul ((slope.comp ht'').norm.pow 4)).mul
    (hb w (by (set_option backward.isDefEq.respectTransparency false in
               let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
               have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
               have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (2 * z - 1).re 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 ((2 * z - 1).re)) q4
               have q6 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (2 * z - 1).re 1 Cash.Proof.eps))
               have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q5 q6
               have q9 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normOne ℝ _) q5 (@Cash.Proof.aj ℝ _ _ _)) hw
               have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
               have q11 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (2 * z - 1).re 1 Cash.Proof.eps)
               have q12 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q11 (@Eq.refl Bool true)
               have q13 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (2 * z - 1).re 1 Cash.Proof.eps))
               have q14 := Cash.Proof.heqMul _ _ _ q9 (Cash.Proof.mulL _ _ _ _ _ _ q10 q12 q13)
               have q15 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q14 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _))
               have q17 := fun (q1 : ¬0 < w.re) => have q8 := (@Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q7 (Cash.Proof.negLT _ _ _ q1) :); have q16 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q15 (@Cash.Proof.cLeaf ℝ _ _ _ _
                 (@Eq.refl Bool true)) :); (Cash.Proof.hfalse q16 :)
               exact Classical.byContradiction q17))))
  rw [zero_mul] at right
  have hp : 0 < ‖z-1‖ ^ 4 * ‖w-1‖ := by positivity
  refine hp.not_ge (le_of_tendsto_of_tendsto left right ?_)
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  simp only [Function.comp_apply]
  have hv (u : ℂ) (hu : u.re = 1) :=
    filled_val K (s := u+x) (by simpa [hu])
  rw [hv z hz, hv w hw, hv 1 one_re, add_sub_cancel_left]
  simp only [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hx.le]
  exact (le_mul_of_one_le_right (by positivity) (three K x hx z hz)).trans
    (le_of_eq (by unfold w; field_simp))

lemma zeros_strip {z : ℂ} (hz : xi K z = 0) : z.re ∈ Set.Ioo (0 : ℝ) 1 := by
  have h {s : ℂ} (hs : xi K s = 0) : s.re < 1 := by
    by_contra! hn
    rcases hn.eq_or_lt with he | hl
    · exact edge_nonzero K he.symm hs
    · exact (xi_jet K hl).nz hs
  have h' := h ((xi_symm K z).trans hz)
  rw [sub_re, one_re] at h'
  exact ⟨by (set_option backward.isDefEq.respectTransparency false in
             let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
             let q3 := Cash.Proof.pre z.re 1 Cash.Proof.eps
             have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 z.re) q4
             have q6 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
             have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q5 q6
             have q9 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q10 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
             have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q5 (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
               (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q3 _ _ rfl) (@Cash.Proof.azl ℝ _ _))) (Cash.Proof.right0 _ _ _ _ _ q9 q10)
             have q12 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 h'
             have q13 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             have q15 := fun (q1 : ¬0 < z.re) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (Cash.Proof.negLT _ _ _ q1) :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q8 q12 q13) :)
             exact Classical.byContradiction q15), h hz⟩

attribute [local instance] ratGal

lemma d_rat : d ℚ = 1 := by simp [d]

lemma core_bound (s : ℂ) {x : ℝ} (hx : 1 < x) (hs : s.re ≤ x) (hs' : 1-s.re ≤ x) :
    ‖xi K s - pole K‖ ≤ ‖s‖ * ‖s-1‖ * ((moment K x).toReal + (moment K x).toReal) := by
  rw [xi, add_sub_cancel_left, norm_mul, norm_mul]
  gcongr
  exact (norm_add_le ..).trans (add_le_add (ray_bound K hs (moments K x hx))
    (ray_bound K (by simpa using hs') (moments K x hx)))

lemma rdLog_rat : rdLog ℚ = 0 := by simp [rdLog]

private lemma ratio :
    Real.pi * (moment ℚ 4).toReal ≤ (moment ℚ 2).toReal := by
  rw [moment_real ℚ (s := 4) (by norm_num), moment_real ℚ (s := 2) (by norm_num),
    ← mul_assoc]
  apply mul_le_mul _ (Real.exp_le_exp.mpr (logits_anti ℚ (by norm_num) (by norm_num)))
    (Real.exp_pos _).le (infFactor_pos ℚ (by norm_num)).le
  have he : Real.pi * Real.exp (C ℚ * 4) = Real.exp (C ℚ * 2) := by
    nth_rw 1 [← Real.exp_log Real.pi_pos]
    rw [← Real.exp_add]
    congr 1
    simp [C, d_rat, k_rat, rdLog_rat]
    ring
  rw [infFactor, infFactor, ← mul_assoc, he]
  norm_num [k_rat, Real.Gamma_two]

lemma no_real_zero (s : ℝ) : xi ℚ s ≠ 0 := by
  intro h
  obtain ⟨hs : 0 < s, hs' : s < 1⟩ := zeros_strip ℚ h
  have hx : (1 : ℝ) < 4 := by norm_num
  have h₁ := core_bound ℚ s hx (by rw [ofReal_re]; (set_option backward.isDefEq.respectTransparency false in
                                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                    let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                    have q4 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre s 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 s) q4
                                                    have q6 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s 1 Cash.Proof.eps))
                                                    have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q5 q6
                                                    have q8 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.gt _ _ _ q7 hs'
                                                    have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                    have q10 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨3, 0, 0⟩) rfl) q9
                                                    have q11 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                    have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 4) q11
                                                    have q13 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 4, 0⟩ Cash.Proof.eps)
                                                    have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 s) q12 q13
                                                    have q16 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨3, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q17 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s 1 Cash.Proof.eps))
                                                    have q19 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q20 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre s 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q21 := Cash.Proof.both _ _ _ _ _ _ _ q19 q20 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                    have q23 := fun (q1 : ¬s ≤ 4) => have q15 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q14 (Cash.Proof.negLE _ _ _ q1) :);
                                                      have q18 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q10 q15 (Cash.Proof.right0 _ _ _ _ _ q16 q17) :); have q22 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q18 q21 :);
                                                      (Cash.Proof.hfalse q22 :)
                                                    exact Classical.byContradiction q23)) (by rw [ofReal_re]; (set_option backward.isDefEq.respectTransparency false in
                                                                                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                                                                               let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                                               have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                                               have q5 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s 1 Cash.Proof.eps))
                                                                                                               have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 s) q4 q5
                                                                                                               have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 hs
                                                                                                               have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                                               have q9 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨3, 0, 0⟩) rfl) q8
                                                                                                               have q10 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                                                                               have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 4) q10
                                                                                                               have q12 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre s 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                               have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 s) q12
                                                                                                               have q14 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                                                                 (Cash.Proof.pre s 1 Cash.Proof.eps))
                                                                                                               have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q13 q14
                                                                                                               have q16 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 3, 0⟩) rfl
                                                                                                               have q17 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 3, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                                                                 (Cash.Proof.pre s 1 Cash.Proof.eps))
                                                                                                               have q18 := Cash.Proof.normSub _ _ _ _ _ q15 q11 (Cash.Proof.left0 _ _ _ _ _ q16 q17)
                                                                                                               have q20 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                                                                                                               have q21 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s 1 Cash.Proof.eps))
                                                                                                               have q24 := fun (q1 : ¬1 - s ≤ 4) => have q19 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 (Cash.Proof.negLE _ _ _ q1) :);
                                                                                                                 have q22 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q9 q19 (Cash.Proof.right0 _ _ _ _ _ q20 q21) :);
                                                                                                                 have q23 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q22 q12 :); (Cash.Proof.hfalse q23 :)
                                                                                                               exact Classical.byContradiction q24))
  rw [h, zero_sub, norm_neg, ← ofReal_one, ← ofReal_sub] at h₁
  simp only [norm_real, Real.norm_eq_abs] at h₁
  have h₂ := core_bound ℚ ((2 : ℝ) : ℂ) hx (by norm_num) (by norm_num)
  rw [xi_real ℚ (moments ℚ) (by norm_num), ← ofReal_one, ← ofReal_sub, ← ofReal_sub] at h₂
  simp only [norm_real, Real.norm_eq_abs] at h₂
  have : |s| * |s-1| ≤ 1 := by (set_option backward.isDefEq.respectTransparency false in
                                let q2 := s - 1
                                let q3 := |q2|
                                let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                let q6 := Cash.Proof.pre s 1 Cash.Proof.eps
                                let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 s) q5 (@Cash.Proof.azr ℝ q4 q7)
                                have q9 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q8 hs
                                have q10 := Cash.Proof.preB s _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                                have q12 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 s) q12
                                let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                                have q15 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q14
                                have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q13 q15
                                have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 hs'
                                have q19 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q4) q19
                                have q21 := @Cash.Proof.ajs ℝ q4 q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 s) q20 q21
                                let q23 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                have q24 := @Cash.Proof.cLeaf ℝ q4 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) q24
                                let q26 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q7
                                let q27 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
                                have q28 := Cash.Proof.normSub _ _ _ _ _ q22 q25 (@Cash.Proof.aj ℝ q4 q26 q27)
                                have q30 := fun (q18 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q28 q18
                                have q32 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q33 := Cash.Proof.both _ _ _ _ _ _ _ q32 q12 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                have q34 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q14) q27
                                have q35 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q22 q33) q25 q34
                                have q37 := fun (q31 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q35 q31
                                have q38 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 q2))
                                have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                have q41 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q6) rfl
                                have q42 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ q6)
                                have q43 := Cash.Proof.hmul _ _ _ _ _ q17 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q40 q41 q42)
                                have q44 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q45 := Cash.Proof.both _ _ _ _ _ _ _ q19 q44 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                have q46 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q22 q33) q45
                                let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
                                have q48 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) q46 (@Cash.Proof.ajs ℝ q4 q47 q26)
                                have q49 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q48 (And.left q38)
                                have q50 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q43 q49 (@Cash.Proof.right0 ℝ _ q26 q47 _ _ _ (@Cash.Proof.both ℝ _ _ _ _ q7 _ q14 _ (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)
                                  (@Cash.Proof.aLeaf ℝ _ q6 _ _ _ rfl) q15) (@Cash.Proof.aj ℝ _ _ q47))
                                have q52 := fun (q39 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q26 q27)) => have q51 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q39 q50 (@Cash.Proof.both ℝ _ q26 q27 _ q47 _ _ _ q33
                                  (@Cash.Proof.cLeaf ℝ _ q23 _ _ rfl) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q51 :)
                                have q53 := Or.resolve_left (Or.imp q30 q37 (And.right q38)) q52
                                have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q6) rfl
                                have q55 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q10 rfl
                                let q56 := Cash.Proof.pre s 2 Cash.Proof.eps
                                let q57 := Cash.Proof.leaf ⟨0, 1, 0⟩ q56
                                have q58 := Cash.Proof.mulL _ _ _ _ _ _ q54 q55 (@Cash.Proof.ajs ℝ q4 q7 q57)
                                have q59 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q6)
                                have q60 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q59 rfl
                                let q61 := Cash.Proof.node q57 q7
                                let q62 := Cash.Proof.pre q3 1 q6
                                have q63 := @Cash.Proof.aj ℝ q4 q61 (Cash.Proof.leaf ⟨0, 1, 0⟩ q62)
                                let q64 := Cash.Proof.pre |s| 1 Cash.Proof.eps
                                have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q64) rfl
                                have q66 := Cash.Proof.preR (|s|) _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q6)
                                have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q66 rfl
                                have q68 := Cash.Proof.mulL _ _ _ _ _ _ q65 q67 (@Cash.Proof.ajs ℝ _ _ _)
                                have q69 := Cash.Proof.preR (|s|) _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q23)
                                have q70 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q69 rfl
                                let q71 := Cash.Proof.pre |s| 1 q6
                                let q72 := Cash.Proof.leaf ⟨1, 0, 0⟩ q64
                                let q73 := Cash.Proof.pre |s| 1 q23
                                let q74 := Cash.Proof.leaf ⟨0, 1, 0⟩ q73
                                have q75 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q71) q72) q74
                                have q76 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q58 q60 q63) (Cash.Proof.mulL _ _ _ _ _ _ q68 q70 q75) (@Cash.Proof.aj ℝ _ _ _)
                                have q77 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q62) (@Eq.refl Bool true)
                                have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q56) rfl
                                have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q6) rfl
                                let q80 := Cash.Proof.leaf ⟨0, 1, 1⟩ q56
                                have q81 := @Cash.Proof.aj ℝ q4 q80 (Cash.Proof.leaf ⟨1, 0, 1⟩ q6)
                                let q82 := Cash.Proof.node q80 (Cash.Proof.leaf ⟨1, 0, 1⟩ q6)
                                let q83 := Cash.Proof.leaf ⟨0, 1, 1⟩ q62
                                have q84 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q78 q79 q81) q77 (@Cash.Proof.aj ℝ q4 q82 q83)
                                have q85 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q73) (@Eq.refl Bool true)
                                have q86 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q71) rfl
                                have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q64) rfl
                                have q88 := Cash.Proof.mulL _ _ _ _ _ _ q86 q87 (@Cash.Proof.aj ℝ _ _ _)
                                let q89 := Cash.Proof.leaf ⟨0, 1, 1⟩ q73
                                let q90 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q71) (Cash.Proof.leaf ⟨1, 0, 1⟩ q64)
                                have q91 := Cash.Proof.mulL _ _ _ _ _ _ q85 q88 (@Cash.Proof.aj ℝ q4 q89 q90)
                                have q92 := Cash.Proof.mulL _ _ _ _ _ _ q84 q91 (@Cash.Proof.aj ℝ _ _ _)
                                have q93 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q53 q76) q92
                                have q94 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q80
                                have q95 := @Cash.Proof.aLeaf ℝ q4 q6 (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                have q96 := Cash.Proof.both _ _ _ _ _ _ _ q94 q95 (@Cash.Proof.aj ℝ _ _ _)
                                let q97 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q80) (Cash.Proof.leaf ⟨0, 1, 1⟩ q6)
                                have q98 := Cash.Proof.right0 _ _ _ _ _ q96 (@Cash.Proof.aj ℝ q4 q97 q83)
                                let q99 := Cash.Proof.node q97 q83
                                let q100 := Cash.Proof.node q89 q90
                                have q101 := Cash.Proof.right0 _ _ _ _ _ q98 (@Cash.Proof.aj ℝ q4 q99 q100)
                                have q103 := @Cash.Proof.cLeaf ℝ q4 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q104 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|s|)) q103
                                let q105 := Cash.Proof.leaf ⟨0, 1, 0⟩ q64
                                have q106 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 s) q104 (@Cash.Proof.aj ℝ q4 q7 q105)
                                have q108 := fun (q102 : |s| = s) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q106 q102
                                have q111 := fun (q109 : |s| = -s) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q14 q105 _ q13 q104 (@Cash.Proof.aj ℝ _ q14 q105)) q109
                                have q112 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 s))
                                have q114 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q6) rfl
                                have q115 := Cash.Proof.hmul _ _ _ _ _ q9 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q114
                                have q116 := And.left (And.right (@Cash.Rules.abs_rule ℝ q4 s))
                                have q117 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ s q72 q14 _ (@Cash.Proof.normAtom ℝ q4 (|s|)) q13 (@Cash.Proof.ajs ℝ _ q72 q14)) q116
                                have q118 := @Cash.Proof.aLeaf ℝ q4 q6 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q119 := Cash.Proof.right0 _ _ _ _ _ q118 (@Cash.Proof.aj ℝ q4 q7 q72)
                                have q120 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q115 q117 q119
                                have q121 := @Cash.Proof.cLeaf ℝ q4 q64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q122 := Cash.Proof.both _ _ _ _ _ _ _ q44 q121 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                have q124 := fun (q113 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q14 q105)) => have q123 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q113 q120 q122 :); (Cash.Proof.hfalse q123 :)
                                have q125 := Or.resolve_right (Or.imp q108 q111 (And.right q112)) q124
                                have q126 := Cash.Proof.preL (|s|) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q23)
                                have q127 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q126 rfl
                                have q128 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q64) rfl
                                have q129 := Cash.Proof.preL (|s|) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q6)
                                have q130 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q129 rfl
                                have q131 := Cash.Proof.mulR _ _ _ _ _ _ q128 q130 (@Cash.Proof.ajs ℝ _ q105 _)
                                let q132 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q71) q105
                                have q133 := Cash.Proof.mulR _ _ _ _ _ _ q131 q127 (@Cash.Proof.ajs ℝ q4 q132 q74)
                                have q134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q6) rfl
                                have q135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q10 rfl
                                have q136 := Cash.Proof.mulR _ _ _ _ _ _ q134 q135 (@Cash.Proof.ajs ℝ q4 q7 q57)
                                have q137 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q6)
                                have q138 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q137 rfl
                                let q139 := Cash.Proof.leaf ⟨1, 0, 0⟩ q62
                                have q140 := Cash.Proof.mulR _ _ _ _ _ _ q136 q138 (@Cash.Proof.aj ℝ q4 q61 q139)
                                have q141 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q61 q139) (Cash.Proof.node q74 q132)
                                have q142 := Cash.Proof.heqMul _ _ _ q125 (Cash.Proof.mulL _ _ _ _ _ _ q140 q133 q141)
                                have q143 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q62) rfl
                                let q144 := Cash.Proof.leaf ⟨1, 0, 1⟩ q62
                                have q145 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q78 q79 q81) q143 (@Cash.Proof.aj ℝ q4 q82 q144)
                                have q146 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q71) rfl
                                have q147 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q64) rfl
                                have q148 := Cash.Proof.mulL _ _ _ _ _ _ q146 q147 (@Cash.Proof.aj ℝ _ _ _)
                                let q149 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q71) (Cash.Proof.leaf ⟨0, 1, 1⟩ q64)
                                have q150 := Cash.Proof.mulL _ _ _ _ _ _ q85 q148 (@Cash.Proof.aj ℝ q4 q89 q149)
                                let q151 := Cash.Proof.node q82 q144
                                let q152 := Cash.Proof.node q89 q149
                                have q153 := Cash.Proof.mulL _ _ _ _ _ _ q145 q150 (@Cash.Proof.aj ℝ q4 q151 q152)
                                have q154 := @Cash.Proof.cLeaf ℝ q4 q62 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                have q155 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                have q156 := @Cash.Proof.aLeaf ℝ q4 q56 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
                                have q157 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q57
                                let q158 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q57
                                have q159 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q156 q157) q155 (@Cash.Proof.azr ℝ q4 q158)
                                have q160 := Cash.Proof.both _ _ _ _ _ _ _ q159 q154 (@Cash.Proof.azr ℝ q4 q158)
                                have q161 := @Cash.Proof.aLeaf ℝ q4 q73 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
                                have q162 := @Cash.Proof.cLeaf ℝ q4 q71 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                have q163 := @Cash.Proof.cLeaf ℝ q4 q64 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                have q164 := Cash.Proof.both _ _ _ _ _ _ _ q162 q163 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                have q165 := Cash.Proof.both _ _ _ _ _ _ _ q161 q164 (@Cash.Proof.azr ℝ q4 q74)
                                have q166 := @Cash.Proof.both ℝ _ q99 q100 q151 q152 q158 q74 (Cash.Proof.node q158 q74) q160 q165 (@Cash.Proof.aj ℝ q4 q158 q74)
                                have q167 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hadd _ _ _ _ _ q17 q93 q101) (Cash.Proof.heqMul _ _ _ q142 q153) q166
                                have q168 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q126 rfl
                                let q169 := Cash.Proof.leaf ⟨1, 0, 0⟩ q73
                                have q170 := @Cash.Proof.normMul ℝ _ (|s|) q3 q72 q47 q169 (@Cash.Proof.normAtom ℝ q4 (|s|)) (@Cash.Proof.normAtom ℝ q4 q3) q168
                                have q171 := @Cash.Proof.ajs ℝ q4 q169 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                have q173 := Cash.Proof.left0 _ _ _ _ _ q19 (@Cash.Proof.azl ℝ q4 q57)
                                have q174 := @Cash.Proof.cLeaf ℝ q4 q73 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q175 := Cash.Proof.both _ _ _ _ _ _ _ q173 q174 (@Cash.Proof.azr ℝ q4 q57)
                                have q177 := @Cash.Proof.cLeaf ℝ q4 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q179 := fun (q1 : ¬|s| * q3 ≤ 1) => have q172 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q170 q20 q171) (Cash.Proof.negLE _ _ _ q1) :);
                                  have q176 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q167 q172 q175 :); have q178 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q9 q9 q11) q176 q177 :);
                                  (Cash.Proof.hfalse q178 :)
                                exact Classical.byContradiction q179)
  have hpos : 0 < (moment ℚ 4).toReal :=
    ENNReal.toReal_pos (moment_pos ℚ hx).ne' (moments ℚ 4 hx).ne
  replace h₁ := h₁.trans (mul_le_mul_of_nonneg_right this (add_nonneg hpos.le hpos.le))
  norm_num at h₂
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q3 := And.left (And.right (@Cash.Rules.abs_rule ℝ q2 (pole ℚ)))
   have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (pole ℚ) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (pole ℚ)) q4
   have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|pole ℚ|)) q5 (@Cash.Proof.ajs ℝ _ _ _)
   have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 q3
   have q8 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 3) q8
   have q10 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre Real.pi 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3, 0⟩ Cash.Proof.eps)
   have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 Real.pi) q9 q10
   have q12 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 Real.pi_gt_three
   have q13 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
   have q14 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre Real.pi 1 Cash.Proof.eps)
   have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) q14 rfl
   have q16 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 2⟩ (Cash.Proof.pre Real.pi 1 Cash.Proof.eps))
   have q17 := Cash.Proof.hmul _ _ _ _ _ q12 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 2⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q13 q15 q16)
   have q18 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) hpos
   have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let q20 := moment ℚ 4
   have q21 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (ENNReal.toReal q20) 1 Cash.Proof.eps)
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q21 (@Eq.refl Bool true)
   have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (Cash.Proof.preL Real.pi _ _ _ 1 q21) (@Eq.refl Bool true)
   have q24 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (ENNReal.toReal q20) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 2⟩ (Cash.Proof.pre Real.pi 1 (Cash.Proof.pre (ENNReal.toReal q20) 1 Cash.Proof.eps)))
   have q25 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q17 q18 (Cash.Proof.mulL _ _ _ _ _ _ q22 q23 q24)
   have q26 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (ENNReal.toReal q20) 1 Cash.Proof.eps)
   have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) q26 (@Eq.refl Bool true)
   have q28 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre Real.pi 1 (Cash.Proof.pre (ENNReal.toReal q20) 1 Cash.Proof.eps))
   have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨6, 0, 0⟩) (⟨2, 0, 0⟩) q28 (@Eq.refl Bool true)
   have q30 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (ENNReal.toReal q20) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre Real.pi 1 (Cash.Proof.pre (ENNReal.toReal q20) 1 Cash.Proof.eps)))
   have q31 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q25 (@Cash.Proof.hpos ℝ q2 (⟨6, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q27 q29 q30)
   have q32 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q33 := moment ℚ 2
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL Real.pi _ _ _ 1 q21) rfl
   have q35 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 Real.pi) (@Cash.Proof.normAtom ℝ q2 (ENNReal.toReal q20)) q34
   have q36 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre Real.pi 1 (Cash.Proof.pre (ENNReal.toReal q20) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q37 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (ENNReal.toReal q33) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre Real.pi 1 (Cash.Proof.pre (ENNReal.toReal q20) 1 Cash.Proof.eps)))
   have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (ENNReal.toReal q33)) (Cash.Proof.normNeg _ _ _ q35 q36) q37
   have q39 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q38 ratio
   have q40 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (ENNReal.toReal q33) 1 Cash.Proof.eps)
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q40 (@Eq.refl Bool true)
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q28 rfl
   have q43 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (ENNReal.toReal q33) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre Real.pi 1 (Cash.Proof.pre (ENNReal.toReal q20) 1 Cash.Proof.eps)))
   have q44 := Cash.Proof.hmul _ _ _ _ _ q39 (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q41 q42 q43)
   have q45 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q31 q44 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _))
   have q46 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (ENNReal.toReal q33) 1 Cash.Proof.eps)
   have q47 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q46 (@Eq.refl Bool true)
   have q48 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 2) (@Cash.Proof.normAtom ℝ q2 (ENNReal.toReal q33)) q47
   have q49 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (ENNReal.toReal q33) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (pole ℚ) 1 Cash.Proof.eps))
   have q50 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (pole ℚ) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q51 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (ENNReal.toReal q33) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q52 := Cash.Proof.both _ _ _ _ _ _ _ q51 q50 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q53 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normSub _ _ _ _ _ q48 q5 q49) q52
   have q54 := (by omega : (Nat.AtLeastTwo (0 + 2)))
   have q55 := @Cash.Proof.normAtom ℝ q2 (|2 * ENNReal.toReal q33 - pole ℚ|)
   have q56 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |2 * ENNReal.toReal q33 - pole ℚ| 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (ENNReal.toReal q33) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (pole ℚ) 1 Cash.Proof.eps)))
   have q57 := @Cash.Rules.abs_rule ℝ q2 (2 * ENNReal.toReal q33 - pole ℚ)
   have q58 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q55 q53 q56) (And.left (And.right q57))
   have q59 := @Cash.Proof.aLeaf ℝ q2 (Cash.Proof.pre (ENNReal.toReal q20) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q60 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (ENNReal.toReal q20)) (@Cash.Proof.normAtom ℝ q2 (ENNReal.toReal q20)) q59
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q21 rfl
   have q62 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q60 q61
   have q63 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |pole ℚ| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q64 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (|pole ℚ|)) q63
   have q65 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (ENNReal.toReal q20) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |pole ℚ| 1 Cash.Proof.eps))
   have q66 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q62 q64 q65) h₁
   have q67 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q21 rfl
   have q68 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 2) q60 q67
   have q69 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |2 * ENNReal.toReal q33 - pole ℚ| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q70 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (ENNReal.toReal q20) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |2 * ENNReal.toReal q33 - pole ℚ| 1 Cash.Proof.eps))
   have q71 := Cash.Proof.normSub _ _ _ _ _ q68 (Cash.Proof.normNeg _ _ _ q55 q69) q70
   have q72 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q71 h₂
   have q73 := @Cash.Proof.aLeaf ℝ q2 (Cash.Proof.pre (ENNReal.toReal q20) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (⟨6, 0, 0⟩) rfl
   have q74 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |pole ℚ| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |2 * ENNReal.toReal q33 - pole ℚ| 1 Cash.Proof.eps))
   have q75 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨6, 0, 0⟩ (Cash.Proof.pre (ENNReal.toReal q20) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |pole ℚ| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
     (Cash.Proof.pre |2 * ENNReal.toReal q33 - pole ℚ| 1 Cash.Proof.eps)))
   have q76 := Cash.Proof.hadd _ _ _ _ _ q66 q72 (Cash.Proof.both _ _ _ _ _ _ _ q73 q74 q75)
   have q77 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q58 q76 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q69
     (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q78 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (pole ℚ) 1 Cash.Proof.eps))
   have q79 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (pole ℚ) 1 Cash.Proof.eps))
   have q80 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (ENNReal.toReal q20) 1 Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
   have q81 := Cash.Proof.both _ _ _ _ _ _ _ q51 (Cash.Proof.right1 _ _ _ _ _ q80 q79) q78
   have q82 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (pole ℚ) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |pole ℚ| 1 Cash.Proof.eps))
   have q83 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q45 q77 (Cash.Proof.right0 _ _ _ _ _ q81 q82)
   have q84 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q83 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q50 q63 (@Cash.Proof.azl ℝ q2 Cash.Proof.z))
   exact Classical.byContradiction (fun (q1 : ¬False) => Cash.Proof.hfalse q84))

end OAI.NumberTheory.RankCircuits.Zeta
