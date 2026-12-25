-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Modulus

/-! PNT difference quotients. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta


open Filter Set DirSeries Real
open scoped Topology

variable (K : Type*) [Field K]

def psi (t : ℝ) := ∑ q ∈ through t, von K q

def err (t : ℝ) := ramps K (exp (-t)) - t

lemma psi_nonneg (t) : 0 ≤ psi K t :=
  Finset.sum_nonneg fun _ _ ↦ von_nonneg ..

lemma psi_mono : Monotone (psi K) := by
  intro t u h
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ von_nonneg ..)
  exact fun _ hq ↦ mem_through.mpr ((mem_through.mp hq).trans h)

lemma support (t u : ℝ) :
    exp (-t)*psi K t * (1 - exp (-u)) ≤ u + (err K (t+u) - err K t) := by
  let S := through (max t (t+u))
  have hs : through t ⊆ S := fun _ hq ↦ mem_through.mpr ((mem_through.mp hq).trans
    (le_max_left ..))
  have h :
      psi K t * (exp (-t) - exp (-(t+u))) + ramps K (exp (-t)) ≤
        ramps K (exp (-(t+u))) := by
    rw [psi, Finset.sum_mul, ramps_cut K _ t le_rfl,
      ramps_cut K _ (max t (t+u)) (by gcongr; exact le_max_right ..),
      ← Finset.sum_add_distrib]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun q _ _ ↦
      mul_nonneg (von_nonneg K q) (le_max_right ..)))
    refine Finset.sum_le_sum fun q hq ↦ ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (von_nonneg K q)
    (set_option backward.isDefEq.respectTransparency false in
     let qq2 := rexp (-(t + u))
     let qq3 := rexp (-PP.y q) - rexp (-t)
     let qq4 := max qq3 0
     let qq5 := rexp (-PP.y q) - qq2
     let qq6 := max qq5 0
     let qq8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let qq9 := max qq3 0
     let qq10 := Cash.Proof.pre (rexp (-t)) 1 Cash.Proof.eps
     have qq11 := @Cash.Proof.cLeaf ℝ qq8 qq10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq8 (rexp (-t))) qq11
     let qq13 := Cash.Proof.pre (rexp (-PP.y q)) 1 Cash.Proof.eps
     let qq14 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq13
     let qq15 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq10
     have qq16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq8 (rexp (-PP.y q))) qq12 (@Cash.Proof.ajs ℝ qq8 qq14 qq15)
     let qq17 := Cash.Proof.pre qq4 1 Cash.Proof.eps
     have qq18 := @Cash.Proof.cLeaf ℝ qq8 qq17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq8 qq4) qq18
     let qq20 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq17
     let qq21 := Cash.Proof.node qq20 qq14
     have qq22 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq8 qq14 qq20) (@Cash.Proof.aj ℝ qq8 qq15 qq21)
     have qq24 := fun (qq7 : qq9 = qq3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq16 qq19 qq22) qq7
     have qq26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq8) qq19 (@Cash.Proof.azl ℝ qq8 qq20)
     have qq28 := fun (qq25 : qq9 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq26 qq25
     have qq29 := And.right (And.right (@Cash.Rules.max_rule ℝ qq8 qq3 0))
     let qq31 := Cash.Proof.pre qq2 1 Cash.Proof.eps
     have qq32 := @Cash.Proof.cLeaf ℝ qq8 qq31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq8 qq2) qq32
     let qq34 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq31
     have qq35 := @Cash.Proof.ajs ℝ qq8 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq10) qq34
     have qq36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq8 (rexp (-t))) qq33 qq35
     let qq37 := Cash.Proof.node qq34 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq10)
     let qq38 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq17
     have qq39 := Cash.Proof.normAdd _ _ _ _ _ qq36 (@Cash.Proof.normAtom ℝ qq8 qq4) (@Cash.Proof.aj ℝ qq8 qq37 qq38)
     let qq40 := Cash.Proof.pre qq6 1 Cash.Proof.eps
     have qq41 := @Cash.Proof.cLeaf ℝ qq8 qq40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq42 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq8 qq6) qq41
     let qq43 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq40
     have qq44 := @Cash.Proof.aj ℝ qq8 qq37 (Cash.Proof.node qq43 qq38)
     have qq45 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq8 qq38 qq43) qq44
     have qq47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq8 (rexp (-PP.y q))) qq33 (@Cash.Proof.ajs ℝ qq8 qq14 qq34)
     have qq48 := @Cash.Proof.cLeaf ℝ qq8 qq31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq49 := @Cash.Proof.cLeaf ℝ qq8 qq13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq50 := Cash.Proof.both _ _ _ _ _ _ _ qq48 qq49 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
     let qq51 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq40
     let qq52 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq13
     have qq53 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq31) (Cash.Proof.node qq51 qq52)
     have qq54 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq8 qq51 qq52) qq53
     have qq55 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq8 qq6) (Cash.Proof.normNeg _ _ _ qq47 qq50) qq54
     have qq56 := @And.left (qq5 ≤ max qq5 0) (0 ≤ max qq5 0 ∧ (max qq5 0 = qq5 ∨ max qq5 0 = 0)) (@Cash.Rules.max_rule ℝ qq8 qq5 0)
     have qq57 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq55 qq56
     have qq61 := @neg_le_neg _ _ _ instIsOrderedAddMonoid _ _ (Iff.mp (@mem_through t q) hq)
     have qq62 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq16 (Iff.mpr (@exp_le_exp (-t) (-PP.y q)) qq61)
     have qq63 := Cash.Proof.hadd _ _ _ _ _ qq62 qq57 (@Cash.Proof.both ℝ _ qq15 qq14 _ _ _ qq51 _ (@Cash.Proof.ajs ℝ _ qq15 _) (@Cash.Proof.right1 ℝ _ qq51 qq52 qq14 _ qq51 qq49 (@Cash.Proof.azr ℝ _ qq51)) (@Cash.Proof.aj ℝ _ _ qq51))
     have qq65 := @Cash.Proof.cLeaf ℝ qq8 qq17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq67 := fun (qq1 : ¬rexp (-t) - qq2 + qq4 ≤ qq6) => have qq46 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq39 qq42 qq45) (@Cash.Proof.negLE ℝ _ _ qq6 qq1) :);
       have qq58 := (Cash.Proof.hadd _ _ _ _ _ qq46 qq57 (@Cash.Proof.both ℝ _ qq37 _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ qq34 _ _ _ _ qq48 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.both ℝ _ qq43 qq38 qq51 qq52 _ _ _
       (@Cash.Proof.cLeaf ℝ _ qq40 _ _ rfl) (@Cash.Proof.aj ℝ _ qq38 qq52) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have qq60 := (fun (qq30 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node qq15 qq21)) =>
       have qq59 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq30 qq58 (@Cash.Proof.both ℝ _ qq15 qq21 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq10 _ _ rfl) (@Cash.Proof.both ℝ _ qq20 qq14 qq38 qq52 _ _ _
       (@Cash.Proof.cLeaf ℝ _ qq17 _ _ rfl) qq49 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)) (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)) :); (Cash.Proof.hfalse qq59 :) :); have qq64 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq46 qq63
       (@Cash.Proof.both ℝ _ qq37 _ _ qq51 _ qq38 qq38 (@Cash.Proof.both ℝ _ qq34 _ _ qq15 _ _ _ qq48 qq11 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)) (@Cash.Proof.left0 ℝ _ qq43 qq38 qq51 _ qq38 (@Cash.Proof.cLeaf ℝ _ qq40 _ _ rfl)
       (@Cash.Proof.azl ℝ _ qq38)) (@Cash.Proof.azl ℝ _ qq38)) :); have qq66 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Or.resolve_left (Or.imp qq24 qq28 qq29) qq60) qq64 qq65 :); (Cash.Proof.hfalse qq66 :)
     exact Classical.byContradiction qq67)
  have he : exp (-(t+u)) = exp (-t) * exp (-u) := by rw [neg_add_rev, exp_add, mul_comm]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := rexp (-t)
   let q3 := psi K t
   let q4 := u + (err K (t + u) - err K t)
   let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q6 := Cash.Proof.pre (rexp (-u)) 1 Cash.Proof.eps
   have q7 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q6)
   have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
   have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 (rexp (-u))) q8
   let q10 := rexp (-(t + u))
   let q11 := Cash.Proof.pre q10 1 Cash.Proof.eps
   have q12 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q10) q12
   let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
   have q15 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 q6)) q14
   have q16 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q9 q13 q15) he
   have q17 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q6)
   have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q17) (@Eq.refl Bool true)
   have q19 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q11)
   have q20 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q19 rfl
   let q21 := Cash.Proof.pre q2 1 (Cash.Proof.pre q3 1 q6)
   let q22 := Cash.Proof.pre q3 1 q11
   let q23 := Cash.Proof.leaf ⟨0, 1, 0⟩ q22
   have q24 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q21) q23
   have q25 := Cash.Proof.heqMul _ _ _ q16 (Cash.Proof.mulL _ _ _ _ _ _ q18 q20 q24)
   let q26 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q27 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q26)
   have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
   have q29 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 q3) q28
   let q30 := Cash.Proof.pre q2 1 q26
   have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q30) (@Eq.refl Bool true)
   have q32 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q6)
   have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q32) (@Eq.refl Bool true)
   let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
   let q35 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
   have q36 := Cash.Proof.mulR _ _ _ _ _ _ q31 q33 (@Cash.Proof.ajs ℝ q5 q34 q35)
   have q37 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp (-u))) q37
   have q39 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
   have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q38 q39
   have q41 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q42 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre u 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q43 := Cash.Proof.both _ _ _ _ _ _ _ q41 q42 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q44 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ t u _ _ _ (@Cash.Proof.normAtom ℝ _ t) (@Cash.Proof.normAtom ℝ q5 u) (@Cash.Proof.aj ℝ _ _ _)) q43
   let q45 := Cash.Proof.pre (ramps K q10) 1 Cash.Proof.eps
   let q46 := Cash.Proof.leaf ⟨1, 0, 0⟩ q45
   have q47 := @Cash.Proof.ajs ℝ q5 q46 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
   have q48 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)) q46) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre u 1 Cash.Proof.eps))
   have q49 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (ramps K q10)) q44 (Cash.Proof.right0 _ _ _ _ _ q47 q48)
   let q50 := ramps K q2
   have q51 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 t) q41
   have q52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q50) q51 (@Cash.Proof.ajs ℝ _ _ _)
   have q53 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q54 := Cash.Proof.pre q50 1 Cash.Proof.eps
   have q55 := @Cash.Proof.cLeaf ℝ q5 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q56 := Cash.Proof.both _ _ _ _ _ _ _ q53 q55 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q57 := Cash.Proof.normSub _ _ _ _ _ q49 (Cash.Proof.normNeg _ _ _ q52 q56) (@Cash.Proof.both ℝ _ _ _ _ _ q46 _ _ (@Cash.Proof.left0 ℝ _ _ q46 _ _ q46 q53 (@Cash.Proof.azl ℝ _ q46)) (@Cash.Proof.aj ℝ _ _ _)
     (@Cash.Proof.aj ℝ _ q46 _))
   have q58 := Cash.Proof.normAdd _ (err K (t + u) - (q50 - t)) _ _ _ (@Cash.Proof.normAtom ℝ q5 u) q57 (@Cash.Proof.right1 ℝ _ q46 _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q42 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ q46 _))
   have q59 := @Cash.Proof.cLeaf ℝ q5 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q60 := @Cash.Proof.cLeaf ℝ q5 q54 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q61 := Cash.Proof.leaf ⟨0, 1, 0⟩ q54
   let q62 := Cash.Proof.leaf ⟨0, 1, 0⟩ q45
   let q63 := Cash.Proof.leaf ⟨1, 0, 0⟩ q54
   have q64 := @Cash.Proof.both ℝ _ q46 q61 q62 q63 Cash.Proof.z Cash.Proof.z Cash.Proof.z q59 q60 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q65 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q29 q40 q36) (Cash.Proof.normNeg q4 _ _ q58 q64) (@Cash.Proof.both ℝ _ q35 q34 q62 q63 _ _ _ (@Cash.Proof.aj ℝ _ q35 q62) (@Cash.Proof.aj ℝ _ q34 q63)
     (@Cash.Proof.aj ℝ _ _ _))
   have q67 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q11)
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q67 rfl
   have q69 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q26)
   have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 rfl
   have q71 := @Cash.Proof.mulR ℝ _ q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) q23 q34 (Cash.Proof.node q34 q23) q68 q70 (@Cash.Proof.ajs ℝ q5 q23 q34)
   have q72 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normSub ℝ _ q2 q10 _ q14 _ (@Cash.Proof.normAtom ℝ q5 q2) q13 (@Cash.Proof.ajs ℝ _ _ q14)) q71
   have q73 := Cash.Proof.normAdd _ _ _ _ _ q72 (@Cash.Proof.normAtom ℝ q5 q50) (@Cash.Proof.left1 ℝ _ q34 q23 q63 _ _ (@Cash.Proof.ajs ℝ _ q23 q63) (@Cash.Proof.aj ℝ _ q34 _))
   have q74 := @Cash.Proof.cLeaf ℝ q5 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q75 := @Cash.Proof.cLeaf ℝ q5 q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q76 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
   have q77 := @Cash.Proof.both ℝ _ q63 q23 q61 q76 Cash.Proof.z Cash.Proof.z Cash.Proof.z q55 q75 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q78 := Cash.Proof.both _ _ _ _ _ _ _ q74 q77 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q79 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (ramps K q10)) (Cash.Proof.normNeg _ _ _ q73 q78) (@Cash.Proof.aj ℝ _ q46 _)
   have q80 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q79 h
   have q81 := @Cash.Proof.cLeaf ℝ q5 q45 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q82 := @Cash.Proof.left1 ℝ _ q35 q62 q46 Cash.Proof.z q35 q81 (@Cash.Proof.azr ℝ q5 q35)
   have q83 := @Cash.Proof.right0 ℝ _ q61 q76 q63 Cash.Proof.z q76 q55 (@Cash.Proof.azl ℝ q5 q76)
   have q84 := @Cash.Proof.both ℝ _ q34 q63 (Cash.Proof.leaf ⟨0, 1, 0⟩ q30) (Cash.Proof.node q61 q76) Cash.Proof.z q76 q76 q74 q83 (@Cash.Proof.azl ℝ q5 q76)
   have q85 := Cash.Proof.both _ _ _ _ _ _ _ q82 q84 (@Cash.Proof.aj ℝ q5 q35 q76)
   have q87 := fun (q1 : ¬q2 * q3 * (1 - rexp (-u)) ≤ q4) => have q66 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q65 (@Cash.Proof.negLE ℝ _ _ q4 q1) :); have q86 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q25
     (Cash.Proof.hadd _ _ _ _ _ q66 q80 q85) (@Cash.Proof.both ℝ _ _ q23 q35 q76 _ _ _ (@Cash.Proof.cLeaf ℝ _ q21 _ _ (@Eq.refl Bool true)) q75 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q86 :)
   exact Classical.byContradiction q87)

set_option maxHeartbeats 4000000 in
lemma quotient {t h δ : ℝ} (hp : 0 < h) (hs : h ≤ 1/2)
    (hu : |err K (t+h) - err K t| ≤ δ)
    (hl : |err K (t+ -h) - err K t| ≤ δ) :
    |exp (-t)*psi K t - 1| * h ≤ 2*(h^2+δ) := by
  have u := support K t h
  have l := support K t (-h)
  rw [neg_neg] at l
  have hu' := Real.norm_exp_sub_one_sub_id_le (by (set_option backward.isDefEq.respectTransparency false in
                                                   let qq3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                   let qq4 := Cash.Proof.pre h 1 Cash.Proof.eps
                                                   have qq5 := @Cash.Proof.cLeaf ℝ qq3 qq4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have qq6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 h) qq5
                                                   let qq7 := Cash.Proof.pre |(-h)| 1 Cash.Proof.eps
                                                   have qq8 := @Cash.Proof.cLeaf ℝ qq3 qq7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have qq9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 (|(-h)|)) qq8
                                                   let qq10 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq4
                                                   let qq11 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq7
                                                   have qq12 := Cash.Proof.normSub _ _ _ _ _ qq6 qq9 (@Cash.Proof.ajs ℝ qq3 qq10 qq11)
                                                   have qq14 := fun (qq2 : |(-h)| = -h) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq12 qq2
                                                   have qq16 := @Cash.Proof.cLeaf ℝ qq3 qq4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let qq17 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq4
                                                   have qq18 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ qq6 qq16) qq9 (@Cash.Proof.ajs ℝ qq3 qq17 qq11)
                                                   have qq20 := fun (qq15 : |(-h)| = - -h) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq18 qq15
                                                   have qq21 := And.right (And.right (@Cash.Rules.abs_rule ℝ qq3 (-h)))
                                                   have qq23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   have qq24 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                                   have qq25 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ qq3 2) qq24
                                                   have qq26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                                   have qq27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ qq3) qq25 qq26
                                                   have qq28 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) qq10
                                                   have qq29 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ qq3 1 2) qq27) qq6 qq28
                                                   have qq30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq29 hs
                                                   have qq31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                                   have qq32 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq4) rfl
                                                   have qq33 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ qq4)
                                                   have qq34 := Cash.Proof.hmul _ _ _ _ _ qq30 (@Cash.Proof.hpos ℝ qq3 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq31 qq32 qq33)
                                                   have qq35 := Eq.trans (Cash.Rules.realNorm (-h)) (@Cash.Proof.normAtom ℝ qq3 (|(-h)|))
                                                   have qq36 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have qq37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq3) qq36
                                                   let qq38 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq7
                                                   have qq39 := @Cash.Proof.ajs ℝ qq3 qq38 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                   have qq41 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq3) (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                                   have qq42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 h) qq41 (@Cash.Proof.azr ℝ qq3 qq17)
                                                   have qq43 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq42 hp
                                                   have qq44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq4) rfl
                                                   have qq45 := Cash.Proof.hmul _ _ _ _ _ qq43 (@Cash.Proof.hpos ℝ qq3 (⟨3, 0, 0⟩) rfl) qq44
                                                   have qq47 := @Cash.Proof.aLeaf ℝ qq3 qq4 (⟨0, 2, 0⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have qq48 := Cash.Proof.right1 _ _ _ _ _ qq47 (@Cash.Proof.aj ℝ qq3 qq38 qq17)
                                                   have qq49 := @Cash.Proof.azl ℝ qq3 (Cash.Proof.node qq38 qq17)
                                                   have qq51 := @Cash.Proof.cLeaf ℝ qq3 qq7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have qq52 := Cash.Proof.both _ _ _ _ _ _ _ qq51 qq16 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                                   have qq57 := @Cash.Proof.aLeaf ℝ qq3 qq4 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have qq58 := Cash.Proof.right1 _ _ _ _ _ qq57 (@Cash.Proof.aj ℝ qq3 qq38 qq10)
                                                   have qq59 := @Cash.Proof.azl ℝ qq3 (Cash.Proof.node qq38 qq10)
                                                   have qq61 := Cash.Proof.both _ _ _ _ _ _ _ qq51 qq5 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                                   have qq63 := fun (qq1 : ¬‖-h‖ ≤ 1) => have qq40 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq35 qq37 qq39) (Cash.Proof.negLE _ _ _ qq1) :);
                                                     have qq46 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq40 qq45 (@Cash.Proof.left1 ℝ _ _ qq38 _ _ _ (@Cash.Proof.aj ℝ _ qq38 _) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                     have qq50 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq34 qq46 (Cash.Proof.both _ _ _ _ _ _ _ qq36 qq48 qq49) :); have qq54 := (fun
                                                     (qq22 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node qq11 qq10)) => have qq53 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq22 qq50 qq52 :); (Cash.Proof.hfalse qq53 :) :);
                                                     have qq55 := (Or.resolve_left (Or.imp qq14 qq20 (And.right qq21)) qq54 :); have qq56 := (Cash.Proof.hadd _ _ _ _ _ qq40 qq43 (@Cash.Proof.left1 ℝ _ _ qq38 qq17 _ _
                                                     (@Cash.Proof.aj ℝ qq3 qq38 qq17) (@Cash.Proof.aj ℝ _ _ _)) :); have qq60 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq34 qq56
                                                     (Cash.Proof.both _ _ _ _ _ _ _ qq36 qq58 qq59) :); have qq62 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq55 qq60 qq61 :); (Cash.Proof.hfalse qq62 :)
                                                   exact Classical.byContradiction qq63) : ‖-h‖ ≤ 1)
  have hl' := Real.norm_exp_sub_one_sub_id_le (by (set_option backward.isDefEq.respectTransparency false in
                                                   let qq3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                   let qq4 := Cash.Proof.pre |h| 1 Cash.Proof.eps
                                                   have qq5 := @Cash.Proof.cLeaf ℝ qq3 qq4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have qq6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 (|h|)) qq5
                                                   let qq7 := Cash.Proof.pre h 1 Cash.Proof.eps
                                                   let qq8 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq7
                                                   let qq9 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq4
                                                   have qq10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 h) qq6 (@Cash.Proof.aj ℝ qq3 qq8 qq9)
                                                   have qq12 := fun (qq2 : |h| = h) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq10 qq2
                                                   have qq14 := @Cash.Proof.cLeaf ℝ qq3 qq7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have qq15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 h) qq14
                                                   let qq16 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq7
                                                   have qq17 := Cash.Proof.normSub _ _ _ _ _ qq15 qq6 (@Cash.Proof.aj ℝ qq3 qq16 qq9)
                                                   have qq19 := fun (qq13 : |h| = -h) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq17 qq13
                                                   have qq20 := And.right (And.right (@Cash.Rules.abs_rule ℝ qq3 h))
                                                   have qq22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   have qq23 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                                   have qq24 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ qq3 2) qq23
                                                   have qq25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                                   have qq26 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ qq3) qq24 qq25
                                                   have qq27 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) qq16
                                                   have qq28 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ qq3 1 2) qq26) qq15 qq27
                                                   have qq29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq28 hs
                                                   have qq30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                                   have qq31 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq7) rfl
                                                   have qq32 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ qq7)
                                                   have qq33 := Cash.Proof.hmul _ _ _ _ _ qq29 (@Cash.Proof.hpos ℝ qq3 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq30 qq31 qq32)
                                                   have qq34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq3) (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                                   have qq35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 h) qq34 (@Cash.Proof.azr ℝ qq3 qq8)
                                                   have qq36 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq35 hp
                                                   have qq37 := Eq.trans (Cash.Rules.realNorm h) (@Cash.Proof.normAtom ℝ qq3 (|h|))
                                                   have qq38 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have qq39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq3) qq38
                                                   let qq40 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq4
                                                   have qq41 := @Cash.Proof.ajs ℝ qq3 qq40 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                   have qq44 := @Cash.Proof.aLeaf ℝ qq3 qq7 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have qq45 := Cash.Proof.right0 _ _ _ _ _ qq44 (@Cash.Proof.aj ℝ qq3 qq16 qq40)
                                                   have qq46 := @Cash.Proof.azl ℝ qq3 (Cash.Proof.node qq16 qq40)
                                                   have qq48 := @Cash.Proof.cLeaf ℝ qq3 qq4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have qq49 := Cash.Proof.both _ _ _ _ _ _ _ qq14 qq48 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                                   have qq53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq7) rfl
                                                   have qq54 := Cash.Proof.hmul _ _ _ _ _ qq36 (@Cash.Proof.hpos ℝ qq3 (⟨3, 0, 0⟩) rfl) qq53
                                                   have qq56 := @Cash.Proof.aLeaf ℝ qq3 qq7 (⟨0, 2, 0⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have qq57 := Cash.Proof.right0 _ _ _ _ _ qq56 (@Cash.Proof.aj ℝ qq3 qq8 qq40)
                                                   have qq58 := Cash.Proof.both _ _ _ _ _ _ _ qq38 qq57 (@Cash.Proof.azl ℝ qq3 (Cash.Proof.node qq8 qq40))
                                                   have qq60 := @Cash.Proof.cLeaf ℝ qq3 qq7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have qq61 := Cash.Proof.both _ _ _ _ _ _ _ qq60 qq48 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                                   have qq63 := fun (qq1 : ¬‖h‖ ≤ 1) => have qq42 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq37 qq39 qq41) (Cash.Proof.negLE _ _ _ qq1) :);
                                                     have qq43 := (Cash.Proof.hadd _ _ _ _ _ qq36 qq42 (@Cash.Proof.right1 ℝ _ _ qq40 qq8 _ _ (@Cash.Proof.aj ℝ _ qq8 qq40) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                     have qq47 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq33 qq43 (Cash.Proof.both _ _ _ _ _ _ _ qq38 qq45 qq46) :); have qq51 := (fun
                                                     (qq21 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node qq8 qq9)) => have qq50 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq21 qq47 qq49 :); (Cash.Proof.hfalse qq50 :) :);
                                                     have qq52 := (Or.resolve_left (Or.imp qq12 qq19 (And.right qq20)) qq51 :); have qq55 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq54 qq42 (@Cash.Proof.right1 ℝ _ _ qq40 _ _ _
                                                     (@Cash.Proof.aj ℝ _ _ qq40) (@Cash.Proof.aj ℝ _ _ _)) :); have qq59 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq33 qq55 qq58 :);
                                                     have qq62 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq52 qq59 qq61 :); (Cash.Proof.hfalse qq62 :)
                                                   exact Classical.byContradiction qq63) : ‖h‖ ≤ 1)
  simp only [norm_neg, Real.norm_eq_abs, sq_abs] at hu' hl'
  generalize exp (-t) * psi K t = y at *
  rcases le_total 1 y with hy | hy
  · rw [abs_of_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                           let qq2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                           have qq3 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have qq4 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have qq5 := Cash.Proof.both _ _ _ _ _ _ _ qq3 qq4 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                           have qq6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ y _ _ _ _ (@Cash.Proof.normAtom ℝ _ y) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
                             (@Cash.Proof.ajs ℝ _ _ _)) qq5
                           have qq7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq2) qq6 (@Cash.Proof.azl ℝ _ _)
                           have qq9 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have qq10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq2) qq9
                           have qq11 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                           have qq12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 y) qq10 qq11
                           have qq13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq12 hy
                           have qq14 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have qq15 := Cash.Proof.both _ _ _ _ _ _ _ qq9 qq14 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                           have qq17 := fun (qq1 : ¬0 ≤ y - 1) => have qq8 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq7 (Cash.Proof.negLE _ _ _ qq1) :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq8 qq13 qq15) :)
                           exact Classical.byContradiction qq17))]
    have hx : (y-1) * (1-exp (-h)) ≤ h^2+δ := by (set_option backward.isDefEq.respectTransparency false in
                                                  rename_i qqi1
                                                  let qq2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                  let qq3 := Cash.Proof.pre (err K t) 1 Cash.Proof.eps
                                                  have qq4 := @Cash.Proof.cLeaf ℝ qq2 qq3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have qq5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 (err K t)) qq4
                                                  have qq6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (err K (t + h))) qq5 (@Cash.Proof.ajs ℝ _ _ _)
                                                  have qq7 := @Cash.Proof.cLeaf ℝ qq2 qq3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  let qq8 := Cash.Proof.pre (err K (t + h)) 1 Cash.Proof.eps
                                                  have qq9 := @Cash.Proof.cLeaf ℝ qq2 qq8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have qq10 := Cash.Proof.both _ _ _ _ _ _ _ qq7 qq9 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                                  let qq11 := err K (t + h) - err K t
                                                  let qq12 := Cash.Proof.pre |qq11| 1 Cash.Proof.eps
                                                  let qq13 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq12
                                                  let qq14 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq8
                                                  have qq15 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq3) (Cash.Proof.node qq13 qq14)
                                                  have qq16 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq2 qq13 qq14) qq15
                                                  have qq17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (|qq11|)) (@Cash.Proof.normNeg _ qq2 _ _ _ qq6 qq10) qq16
                                                  have qq18 := And.left (And.right (@Cash.Rules.abs_rule ℝ qq2 qq11))
                                                  have qq19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq17 qq18
                                                  let qq20 := Cash.Proof.pre y 1 Cash.Proof.eps
                                                  have qq21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq2 qq20) rfl
                                                  let qq22 := Cash.Proof.pre (rexp (-h)) 1 Cash.Proof.eps
                                                  have qq23 := Cash.Proof.preL y _ _ _ 1 (@Cash.Proof.epsL ℝ qq2 qq22)
                                                  have qq24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq23 rfl
                                                  have qq25 := Cash.Proof.mulR _ _ _ _ _ _ qq21 qq24 (@Cash.Proof.aj ℝ _ _ _)
                                                  have qq26 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 y) (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                    (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.aj ℝ _ _ _)) qq25
                                                  have qq27 := @Cash.Proof.cLeaf ℝ qq2 qq20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  let qq28 := Cash.Proof.pre y 1 qq22
                                                  have qq29 := @Cash.Proof.cLeaf ℝ qq2 qq28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have qq30 := Cash.Proof.both _ _ _ _ _ _ _ qq27 qq29 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                                  have qq31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ h qq11 _ _ _ (@Cash.Proof.normAtom ℝ _ h) qq6 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                                    (@Cash.Proof.aj ℝ _ _ _))) (Cash.Proof.normNeg _ _ _ qq26 qq30) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                  have qq32 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq31 u
                                                  have qq33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq2 Cash.Proof.eps) rfl
                                                  have qq34 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq20)
                                                  have qq35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq2 qq22) rfl
                                                  have qq36 := Cash.Proof.mulL _ _ _ _ _ _ qq35 qq24 (@Cash.Proof.ajs ℝ _ _ _)
                                                  let qq37 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq22
                                                  have qq38 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq20)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq28) qq37)
                                                  have qq39 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq33 qq21 qq34) qq36 qq38
                                                  have qq40 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ y _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 y) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _)
                                                    (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
                                                    (@Cash.Proof.cLeaf ℝ _ qq22 _ _ rfl)) (@Cash.Proof.aj ℝ _ _ _)) qq39
                                                  have qq41 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq2 h)
                                                  have qq42 := Cash.Proof.preB h _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq2 Cash.Proof.eps)
                                                  have qq43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq42 rfl
                                                  let qq44 := Cash.Proof.pre h 2 Cash.Proof.eps
                                                  let qq45 := Cash.Proof.pre δ 1 Cash.Proof.eps
                                                  have qq46 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq44) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq45)
                                                  have qq47 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq41 qq43) (@Cash.Proof.normAtom ℝ qq2 δ) qq46
                                                  have qq48 := @Cash.Proof.cLeaf ℝ qq2 qq45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have qq49 := @Cash.Proof.cLeaf ℝ qq2 qq44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have qq50 := Cash.Proof.both _ _ _ _ _ _ _ qq48 qq49 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                                  have qq51 := Cash.Proof.normSub _ _ _ _ _ qq40 (Cash.Proof.normNeg _ _ _ qq47 qq50) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                  have qq53 := @Cash.Proof.cLeaf ℝ qq2 qq20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have qq54 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                  let qq55 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq3
                                                  let qq56 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq45) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq44)
                                                  let qq57 := Cash.Proof.node qq55 qq56
                                                  have qq58 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq57
                                                  have qq59 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq53 qq54) (@Cash.Proof.aj ℝ qq2 qq55 qq56) qq58
                                                  have qq60 := @Cash.Proof.cLeaf ℝ qq2 qq28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  let qq61 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq8
                                                  let qq62 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre h 1 Cash.Proof.eps)
                                                  let qq63 := Cash.Proof.node qq37 qq61
                                                  have qq64 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq2 qq61 qq37) (@Cash.Proof.aj ℝ qq2 qq62 qq63)
                                                  let qq65 := Cash.Proof.node qq62 qq63
                                                  have qq66 := Cash.Proof.both _ _ _ _ _ _ _ qq60 qq64 (@Cash.Proof.azl ℝ qq2 qq65)
                                                  have qq67 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq57) qq65
                                                  have qq69 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre h 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have qq70 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 h) qq69
                                                  have qq71 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre h 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have qq72 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have qq73 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq2) qq72
                                                  have qq74 := @Cash.Proof.ajs ℝ qq2 qq37 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                  have qq75 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (rexp (-h))) qq73 qq74
                                                  have qq76 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node qq62 qq37)
                                                  have qq77 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq2 qq37 qq62) qq76
                                                  have qq78 := Cash.Proof.normSub _ _ _ _ _ qq75 (Cash.Proof.normNeg _ _ _ qq70 qq71) qq77
                                                  have qq79 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have qq80 := @Cash.Proof.cLeaf ℝ qq2 qq22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have qq81 := Cash.Proof.both _ _ _ _ _ _ _ qq69 qq80 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                                  have qq82 := Cash.Proof.both _ _ _ _ _ _ _ qq79 qq81 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                                  let qq83 := |rexp (-h) - 1 - -h|
                                                  let qq84 := Cash.Proof.pre qq83 1 Cash.Proof.eps
                                                  let qq85 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq84
                                                  let qq86 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre h 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq22)
                                                  have qq87 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node qq85 qq86)
                                                  have qq88 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq2 qq85 qq86) qq87
                                                  have qq89 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 qq83) (Cash.Proof.normNeg _ _ _ qq78 qq82) qq88
                                                  have qq90 := And.right (@Cash.Rules.abs_rule ℝ qq2 (rexp (-h) - 1 - -h))
                                                  have qq91 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq89 (And.left qq90)
                                                  have qq92 := @Cash.Proof.cLeaf ℝ qq2 qq12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  let qq93 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq12
                                                  have qq94 := @Cash.Proof.normNeg ℝ _ (|qq11|) qq13 qq93 (@Cash.Proof.normAtom ℝ qq2 (|qq11|)) qq92
                                                  have qq95 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq45) qq93
                                                  have qq96 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 δ) qq94 qq95
                                                  have qq97 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq96 hu
                                                  have qq98 := @Cash.Proof.cLeaf ℝ qq2 qq84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have qq99 := @Cash.Proof.normNeg ℝ _ qq83 qq85 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq84) (@Cash.Proof.normAtom ℝ qq2 qq83) qq98
                                                  have qq100 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq44) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq84)
                                                  have qq101 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq41 qq43) qq99 qq100
                                                  have qq102 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq101 hu'
                                                  have qq103 := Cash.Proof.hadd _ _ _ _ _ qq97 qq102 (@Cash.Proof.both ℝ _ _ qq93 _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.ajs ℝ _ qq93 _) (@Cash.Proof.aj ℝ _ _ _))
                                                  have qq104 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq91 qq103 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.both ℝ _ qq85 qq86 _ qq93 _ _ _ qq98
                                                    (@Cash.Proof.ajs ℝ _ qq86 qq93) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                  have qq105 := @Cash.Proof.cLeaf ℝ qq2 qq45 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have qq106 := @Cash.Proof.cLeaf ℝ qq2 qq44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have qq107 := Cash.Proof.both _ _ _ _ _ _ _ qq105 qq106 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                                  have qq108 := Cash.Proof.left1 _ _ _ _ _ qq107 (@Cash.Proof.azr ℝ qq2 qq55)
                                                  have qq109 := Cash.Proof.both _ _ _ _ _ _ _ qq79 qq108 (@Cash.Proof.azl ℝ qq2 qq55)
                                                  have qq110 := @Cash.Proof.left0 ℝ _ qq37 qq61 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq22) Cash.Proof.z qq61 qq80 (@Cash.Proof.azl ℝ qq2 qq61)
                                                  have qq111 := Cash.Proof.both _ _ _ _ _ _ _ qq69 qq110 (@Cash.Proof.azl ℝ qq2 qq61)
                                                  have qq112 := Cash.Proof.right1 _ _ _ _ _ qq111 (@Cash.Proof.aj ℝ qq2 qq93 qq61)
                                                  have qq113 := Cash.Proof.both _ _ _ _ _ _ _ qq109 qq112 (@Cash.Proof.aj ℝ _ qq55 _)
                                                  have qq116 := fun (qq1 : ¬(y - 1) * (1 - rexp (-h)) ≤ h ^ 2 + δ) => have qq52 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq51 (@Cash.Proof.negLE ℝ _ _ _ qq1) :);
                                                    have qq68 := (Cash.Proof.hadd _ _ _ _ _ qq32 qq52 (Cash.Proof.both _ _ _ _ _ _ _ qq59 qq66 qq67) :);
                                                    have qq114 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq68 qq104 qq113 :); have qq115 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq19 qq114
                                                    (@Cash.Proof.both ℝ _ _ _ qq55 _ _ _ _ qq4 (@Cash.Proof.both ℝ _ qq13 qq14 qq93 qq61 _ _ _ qq92 (@Cash.Proof.cLeaf ℝ _ qq8 _ _ rfl) (@Cash.Proof.azl ℝ qq2 Cash.Proof.z))
                                                    (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)) :); (Cash.Proof.hfalse qq115 :)
                                                  exact Classical.byContradiction qq116)
    have he : h ≤ 2*(1-exp (-h)) := by (set_option backward.isDefEq.respectTransparency false in
                                        have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                        let qq3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                        let qq4 := Cash.Proof.pre (rexp (-h)) 1 Cash.Proof.eps
                                        have qq5 := @Cash.Proof.cLeaf ℝ qq3 qq4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 (rexp (-h))) qq5
                                        have qq7 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq4)
                                        have qq8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq3) qq6 qq7
                                        have qq9 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                        have qq10 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq4) rfl
                                        have qq11 := Cash.Proof.mulR _ _ _ _ _ _ qq9 qq10 (@Cash.Proof.aj ℝ _ _ _)
                                        have qq12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq3 2) qq8 qq11
                                        have qq13 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                        have qq14 := @Cash.Proof.cLeaf ℝ qq3 qq4 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq15 := Cash.Proof.both _ _ _ _ _ _ _ qq13 qq14 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                        have qq16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 h) (Cash.Proof.normNeg _ _ _ qq12 qq15) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                        have qq18 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                        have qq19 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ qq3 2) qq18
                                        have qq20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                        have qq21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ qq3) qq19 qq20
                                        let qq22 := Cash.Proof.pre h 1 Cash.Proof.eps
                                        have qq23 := @Cash.Proof.cLeaf ℝ qq3 qq22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 h) qq23
                                        let qq25 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq22
                                        have qq26 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) qq25
                                        have qq27 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ qq3 1 2) qq21) qq24 qq26
                                        have qq28 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq27 hs
                                        have qq29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                        have qq30 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq22) rfl
                                        let qq31 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq22
                                        have qq32 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq31
                                        have qq33 := Cash.Proof.hmul _ _ _ _ _ qq28 (@Cash.Proof.hpos ℝ qq3 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq29 qq30 qq32)
                                        have qq34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq3) (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                        let qq35 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq22
                                        have qq36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 h) qq34 (@Cash.Proof.azr ℝ qq3 qq35)
                                        have qq37 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq36 hp
                                        have qq38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq22) rfl
                                        have qq39 := Cash.Proof.preB h _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps)
                                        have qq40 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) qq39 rfl
                                        let qq41 := Cash.Proof.pre h 2 Cash.Proof.eps
                                        have qq42 := @Cash.Proof.ajs ℝ qq3 qq35 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq41)
                                        have qq43 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ qq33 qq37 (Cash.Proof.mulL _ _ _ _ _ _ qq38 qq40 qq42)
                                        have qq44 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq3 h)
                                        have qq45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq39 rfl
                                        let qq46 := |rexp (-h) - 1 - -h|
                                        let qq47 := Cash.Proof.pre qq46 1 Cash.Proof.eps
                                        have qq48 := @Cash.Proof.cLeaf ℝ qq3 qq47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq49 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 qq46) qq48
                                        have qq50 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq41) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq47)
                                        have qq51 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq44 qq45) qq49 qq50
                                        have qq52 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq51 hu'
                                        have qq53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq41) rfl
                                        have qq54 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq47) (@Eq.refl Bool true)
                                        let qq55 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq41
                                        have qq56 := @Cash.Proof.aj ℝ qq3 qq55 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq47)
                                        have qq57 := Cash.Proof.hmul _ _ _ _ _ qq52 (@Cash.Proof.hpos ℝ qq3 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq53 qq54 qq56)
                                        have qq58 := @Cash.Proof.cLeaf ℝ qq3 qq22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq59 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq60 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq3) qq59
                                        have qq61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (rexp (-h))) qq60 (@Cash.Proof.ajs ℝ _ _ _)
                                        have qq62 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq35
                                        have qq63 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq35) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq4)
                                        have qq64 := Cash.Proof.normSub _ _ _ _ _ qq61 (Cash.Proof.normNeg _ _ _ qq24 qq58) (Cash.Proof.left0 _ _ _ _ _ qq62 qq63)
                                        have qq65 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq66 := Cash.Proof.both _ _ _ _ _ _ _ qq65 qq23 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                        have qq67 := Cash.Proof.both _ _ _ _ _ _ _ qq66 qq5 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                        have qq68 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 qq46) (Cash.Proof.normNeg _ _ _ qq64 qq67) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ qq25 _ _ _
                                          (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ qq25)) (@Cash.Proof.aj ℝ _ _ _))
                                        have qq69 := And.right (@Cash.Rules.abs_rule ℝ qq3 (rexp (-h) - 1 - -h))
                                        have qq70 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq68 (And.left qq69)
                                        have qq71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq4) rfl
                                        have qq72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                        have qq73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq47) rfl
                                        let qq74 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq47
                                        have qq75 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) qq74
                                        let qq76 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) qq74
                                        have qq77 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq72 qq73 qq75) qq30 (@Cash.Proof.aj ℝ qq3 qq76 qq31)
                                        let qq78 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq4
                                        have qq79 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node qq76 qq31) qq78
                                        have qq80 := Cash.Proof.hmul _ _ _ _ _ qq70 (@Cash.Proof.hpos ℝ qq3 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq77 qq71 qq79)
                                        have qq81 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) qq55
                                        have qq82 := @Cash.Proof.cLeaf ℝ qq3 qq47 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq83 := @Cash.Proof.left1 ℝ _ qq55 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq47) qq74 Cash.Proof.z qq55 qq82 (@Cash.Proof.azr ℝ qq3 qq55)
                                        let qq84 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) qq55
                                        have qq85 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq83 qq81) (@Cash.Proof.aj ℝ qq3 qq84 qq31)
                                        have qq86 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node qq84 qq31) qq78
                                        have qq87 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq57 qq80 (Cash.Proof.right0 _ _ _ _ _ qq85 qq86)
                                        have qq88 := @Cash.Proof.cLeaf ℝ qq3 qq41 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq89 := @Cash.Proof.azr ℝ qq3 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                        have qq90 := @Cash.Proof.aLeaf ℝ qq3 qq22 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq91 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) qq25
                                        have qq92 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq88 qq89) qq90 qq91
                                        have qq93 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) qq25) qq78
                                        have qq94 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq43 qq87 (Cash.Proof.right0 _ _ _ _ _ qq92 qq93)
                                        have qq96 := fun (qq1 : ¬h ≤ 2 * (1 - rexp (-h))) => have qq17 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq16 (@Cash.Proof.negLE ℝ _ h _ qq1) :);
                                          have qq95 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq17 qq94 (@Cash.Proof.both ℝ _ _ _ _ qq78 _ _ _ (@Cash.Proof.both ℝ _ _ qq35 _ qq25 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
                                          (@Eq.refl Bool true)) qq23 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ qq4 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) :); (Cash.Proof.hfalse qq95 :)
                                        exact Classical.byContradiction qq96)
    (set_option backward.isDefEq.respectTransparency false in
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let qq3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let qq4 := Cash.Proof.pre (rexp (-h)) 1 Cash.Proof.eps
     have qq5 := @Cash.Proof.cLeaf ℝ qq3 qq4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 (rexp (-h))) qq5
     let qq7 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq4
     have qq8 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq7
     have qq9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq3) qq6 qq8
     have qq10 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
     have qq11 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq4) rfl
     have qq12 := Cash.Proof.mulR _ _ _ _ _ _ qq10 qq11 (@Cash.Proof.aj ℝ _ _ _)
     have qq13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq3 2) qq9 qq12
     let qq14 := Cash.Proof.pre h 1 Cash.Proof.eps
     have qq15 := @Cash.Proof.cLeaf ℝ qq3 qq14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 h) qq15
     have qq17 := Cash.Proof.normSub _ _ _ _ _ qq13 qq16 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have qq18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq17 he
     have qq19 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
     have qq20 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq3 qq14) rfl
     have qq21 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq4) rfl
     let qq22 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq14
     have qq23 := Cash.Proof.mulL _ _ _ _ _ _ qq20 qq21 (@Cash.Proof.aj ℝ qq3 qq22 qq7)
     let qq24 := Cash.Proof.node qq22 qq7
     have qq25 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq24
     have qq26 := Cash.Proof.hmul _ _ _ _ _ qq18 (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq19 qq23 qq25)
     have qq27 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq3) qq27
     let qq29 := Cash.Proof.pre y 1 Cash.Proof.eps
     let qq30 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq29
     have qq31 := @Cash.Proof.ajs ℝ qq3 qq30 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have qq32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 y) qq28 qq31
     have qq33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq32 hy
     have qq34 := Cash.Proof.preL h _ _ _ 1 (@Cash.Proof.epsL ℝ qq3 qq29)
     have qq35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) qq34 rfl
     have qq36 := Cash.Proof.preR y _ _ _ 1 (@Cash.Proof.epsR ℝ qq3 qq4)
     have qq37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq36 rfl
     have qq38 := Cash.Proof.mulL _ _ _ _ _ _ qq35 qq37 (@Cash.Proof.ajs ℝ _ _ _)
     have qq39 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq3 qq14) rfl
     have qq40 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq4) rfl
     have qq41 := Cash.Proof.mulL _ _ _ _ _ _ qq39 qq40 (@Cash.Proof.aj ℝ _ _ _)
     let qq42 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ qq14) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq4)
     let qq43 := Cash.Proof.pre y 1 qq4
     let qq44 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq43
     let qq45 := Cash.Proof.pre h 1 qq29
     let qq46 := Cash.Proof.node qq44 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq45)
     have qq47 := Cash.Proof.mulR _ _ _ _ _ _ qq41 qq38 (@Cash.Proof.ajs ℝ qq3 qq42 qq46)
     have qq48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
     have qq49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq29) rfl
     have qq50 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq30
     let qq51 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq30
     let qq52 := Cash.Proof.node qq46 qq42
     have qq53 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ qq48 qq49 qq50) qq47 (@Cash.Proof.aj ℝ qq3 qq51 qq52)
     have qq54 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ qq26 qq33 qq53
     have qq55 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq14) rfl
     have qq56 := Cash.Proof.preR h _ _ _ 1 (@Cash.Proof.epsR ℝ qq3 qq29)
     have qq57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq56 rfl
     have qq58 := Cash.Proof.mulL _ _ _ _ _ _ qq55 qq57 (@Cash.Proof.ajs ℝ _ _ _)
     have qq59 := Cash.Proof.normMul _ _ _ _ _ qq32 (@Cash.Proof.normAtom ℝ qq3 h) qq58
     have qq60 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq3 h)
     have qq61 := Cash.Proof.preB h _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps)
     have qq62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq61 rfl
     let qq63 := Cash.Proof.pre h 2 Cash.Proof.eps
     let qq64 := Cash.Proof.pre δ 1 Cash.Proof.eps
     have qq65 := @Cash.Proof.ajs ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq63) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq64)
     have qq66 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq60 qq62) (@Cash.Proof.normAtom ℝ qq3 δ) qq65
     have qq67 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq64) rfl
     have qq68 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq63) rfl
     have qq69 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq64) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq63)
     have qq70 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq3 2) qq66 (Cash.Proof.mulR _ _ _ _ _ _ qq67 qq68 qq69)
     have qq71 := @Cash.Proof.cLeaf ℝ qq3 qq64 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have qq72 := @Cash.Proof.cLeaf ℝ qq3 qq63 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have qq73 := Cash.Proof.both _ _ _ _ _ _ _ qq71 qq72 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq74 := Cash.Proof.normSub _ _ _ _ _ qq59 (Cash.Proof.normNeg _ _ _ qq70 qq73) (@Cash.Proof.ajs ℝ _ _ _)
     have qq76 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq64) rfl
     have qq77 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq63) rfl
     have qq78 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq64) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq63)
     have qq79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq3 qq45) rfl
     have qq80 := Cash.Proof.mulL _ _ _ _ _ _ qq79 qq20 (@Cash.Proof.aj ℝ _ _ qq22)
     let qq81 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq45
     have qq82 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq64) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq63)) (Cash.Proof.node qq81 qq22)
     have qq83 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq76 qq77 qq78) qq80 qq82
     have qq85 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
     have qq86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq29) rfl
     have qq87 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq4) rfl
     have qq88 := Cash.Proof.preL y _ _ _ 1 (@Cash.Proof.epsL ℝ qq3 qq4)
     have qq89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq88 rfl
     have qq90 := Cash.Proof.mulL _ _ _ _ _ _ qq87 qq89 (@Cash.Proof.ajs ℝ _ _ qq44)
     have qq91 := @Cash.Proof.aj ℝ qq3 qq51 (Cash.Proof.node qq44 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq4))
     have qq92 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq85 qq86 qq50) qq90 qq91
     have qq93 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq94 := @Cash.Proof.cLeaf ℝ qq3 qq29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq95 := Cash.Proof.both _ _ _ _ _ _ _ qq93 qq94 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq96 := @Cash.Proof.cLeaf ℝ qq3 qq43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq97 := Cash.Proof.both _ _ _ _ _ _ _ qq96 qq5 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq98 := Cash.Proof.both _ _ _ _ _ _ _ qq95 qq97 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq99 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normMul _ _ _ _ _ qq32 qq9 qq92) qq98
     have qq100 := Cash.Proof.normSub _ _ _ _ _ qq66 qq99 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have qq101 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq100 hx
     have qq102 := @Cash.Proof.cLeaf ℝ qq3 qq64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq103 := @Cash.Proof.cLeaf ℝ qq3 qq63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq104 := Cash.Proof.both _ _ _ _ _ _ _ qq102 qq103 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     let qq105 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq29)
     have qq106 := Cash.Proof.right1 _ _ _ _ _ qq104 (@Cash.Proof.azr ℝ qq3 qq105)
     let qq107 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq43
     let qq108 := Cash.Proof.node qq107 qq81
     have qq109 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq3 qq81 qq107) (@Cash.Proof.aj ℝ qq3 qq22 qq7) (@Cash.Proof.aj ℝ qq3 qq108 qq24)
     let qq110 := Cash.Proof.node qq108 qq24
     have qq111 := Cash.Proof.both _ _ _ _ _ _ _ qq106 qq109 (@Cash.Proof.aj ℝ qq3 qq105 qq110)
     have qq113 := @Cash.Proof.cLeaf ℝ qq3 qq45 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have qq114 := Cash.Proof.both _ _ _ _ _ _ _ qq96 qq113 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq115 := @Cash.Proof.cLeaf ℝ qq3 qq14 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have qq116 := Cash.Proof.both _ _ _ _ _ _ _ qq115 qq5 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq117 := Cash.Proof.both _ _ _ _ _ _ _ qq114 qq116 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq118 := @Cash.Proof.both ℝ _ qq51 qq52 qq105 qq110 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq95 qq117 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq120 := fun (qq1 : ¬(y - 1) * h ≤ 2 * (h ^ 2 + δ)) => have qq75 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq74 (@Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq84 := (Cash.Proof.hmul _ _ _ _ _ qq75 (@Cash.Proof.hpos ℝ qq3
       (⟨1, 0, 1⟩) rfl) qq83 :); have qq112 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq84 qq101 qq111 :); have qq119 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq54 qq112 qq118 :); (Cash.Proof.hfalse qq119 :)
     exact Classical.byContradiction qq120)
  · rw [abs_of_nonpos (by (set_option backward.isDefEq.respectTransparency false in
                           let qq2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                           have qq3 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have qq4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 y) qq3
                           have qq5 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
                           have qq6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq2) qq4 qq5
                           have qq7 := @Cash.Proof.certify _ qq2 Cash.Proof.Kind.ge _ _ _ qq6 hy
                           have qq8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq2) (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                           have qq9 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have qq10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq2) qq9
                           have qq11 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                           have qq12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 y) qq10 qq11
                           have qq13 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps)))
                           have qq15 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have qq16 := Cash.Proof.both _ _ _ _ _ _ _ qq9 qq15 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                           have qq18 := fun (qq1 : ¬y - 1 ≤ 0) => have qq14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq12 qq8 qq13) (Cash.Proof.negLE _ _ _ qq1) :);
                             (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq7 qq14 qq16) :)
                           exact Classical.byContradiction qq18))]
    have hx : (1-y) * (exp h-1) ≤ h^2+δ := by (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qqi1
                                               let qq2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                               let qq3 := err K (t + -h)
                                               let qq4 := Cash.Proof.pre (err K t) 1 Cash.Proof.eps
                                               have qq5 := @Cash.Proof.cLeaf ℝ qq2 qq4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have qq6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 (err K t)) qq5
                                               have qq7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 qq3) qq6 (@Cash.Proof.ajs ℝ _ _ _)
                                               have qq8 := @Cash.Proof.cLeaf ℝ qq2 qq4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               let qq9 := Cash.Proof.pre qq3 1 Cash.Proof.eps
                                               have qq10 := @Cash.Proof.cLeaf ℝ qq2 qq9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have qq11 := Cash.Proof.both _ _ _ _ _ _ _ qq8 qq10 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                               let qq12 := |qq3 - err K t|
                                               let qq13 := Cash.Proof.pre qq12 1 Cash.Proof.eps
                                               let qq14 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq13
                                               let qq15 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq9
                                               have qq16 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq4) (Cash.Proof.node qq14 qq15)
                                               have qq17 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq2 qq14 qq15) qq16
                                               have qq18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 qq12) (@Cash.Proof.normNeg _ qq2 _ _ _ qq7 qq11) qq17
                                               have qq19 := And.right (@Cash.Rules.abs_rule ℝ qq2 (qq3 - err K t))
                                               have qq20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq18 (And.left qq19)
                                               let qq21 := Cash.Proof.pre y 1 Cash.Proof.eps
                                               have qq22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq2 qq21) rfl
                                               let qq23 := Cash.Proof.pre (rexp h) 1 Cash.Proof.eps
                                               have qq24 := Cash.Proof.preL y _ _ _ 1 (@Cash.Proof.epsL ℝ qq2 qq23)
                                               have qq25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq24 rfl
                                               have qq26 := Cash.Proof.mulR _ _ _ _ _ _ qq22 qq25 (@Cash.Proof.aj ℝ _ _ _)
                                               have qq27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 y) (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
                                                 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.aj ℝ _ _ _)) qq26
                                               have qq28 := @Cash.Proof.cLeaf ℝ qq2 qq21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               let qq29 := Cash.Proof.pre y 1 qq23
                                               have qq30 := @Cash.Proof.cLeaf ℝ qq2 qq29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have qq31 := Cash.Proof.both _ _ _ _ _ _ _ qq28 qq30 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                               let qq32 := Cash.Proof.pre h 1 Cash.Proof.eps
                                               have qq33 := @Cash.Proof.cLeaf ℝ qq2 qq32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have qq34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 h) qq33
                                               have qq35 := Cash.Proof.normAdd _ _ _ _ _ qq34 qq7 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                               let qq36 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq4
                                               have qq37 := @Cash.Proof.ajs ℝ qq2 qq36 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq21)
                                               let qq38 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq32
                                               let qq39 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq9
                                               let qq40 := Cash.Proof.node qq38 qq39
                                               let qq41 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq29
                                               have qq42 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq21) qq36) (Cash.Proof.node qq41 qq40)
                                               have qq43 := Cash.Proof.both _ _ _ _ _ _ _ qq37 (@Cash.Proof.ajs ℝ qq2 qq40 qq41) qq42
                                               have qq44 := Cash.Proof.normSub _ _ _ _ _ qq35 (Cash.Proof.normNeg _ _ _ qq27 qq31) qq43
                                               have qq45 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq44 l
                                               have qq46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq2 Cash.Proof.eps) rfl
                                               have qq47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq2 qq21) rfl
                                               have qq48 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq21)
                                               have qq49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq2 qq23) rfl
                                               have qq50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq24 rfl
                                               have qq51 := Cash.Proof.mulL _ _ _ _ _ _ qq49 qq50 (@Cash.Proof.ajs ℝ _ _ _)
                                               let qq52 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq23
                                               have qq53 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq21)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq29) qq52)
                                               have qq54 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq46 qq47 qq48) qq51 qq53
                                               have qq55 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ y _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normNeg ℝ _ y _ _ (@Cash.Proof.normAtom ℝ qq2 y) qq28)
                                                 (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
                                                 (@Cash.Proof.ajs ℝ _ _ _)) qq54
                                               have qq56 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq2 h)
                                               have qq57 := Cash.Proof.preB h _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq2 Cash.Proof.eps)
                                               have qq58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq57 rfl
                                               let qq59 := Cash.Proof.pre h 2 Cash.Proof.eps
                                               let qq60 := Cash.Proof.pre δ 1 Cash.Proof.eps
                                               have qq61 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq59) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq60)
                                               have qq62 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq56 qq58) (@Cash.Proof.normAtom ℝ qq2 δ) qq61
                                               have qq63 := @Cash.Proof.cLeaf ℝ qq2 qq60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have qq64 := @Cash.Proof.cLeaf ℝ qq2 qq59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have qq65 := Cash.Proof.both _ _ _ _ _ _ _ qq63 qq64 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                               have qq66 := Cash.Proof.normSub _ _ _ _ _ qq55 (Cash.Proof.normNeg _ _ _ qq62 qq65) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                               have qq68 := @Cash.Proof.cLeaf ℝ qq2 qq21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have qq69 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                               let qq70 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq60) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq59)
                                               let qq71 := Cash.Proof.node qq36 qq70
                                               have qq72 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq71
                                               have qq73 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq68 qq69) (@Cash.Proof.aj ℝ qq2 qq36 qq70) qq72
                                               have qq74 := @Cash.Proof.cLeaf ℝ qq2 qq29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               let qq75 := Cash.Proof.node qq52 qq39
                                               have qq76 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq2 qq39 qq52) (@Cash.Proof.aj ℝ qq2 qq38 qq75)
                                               let qq77 := Cash.Proof.node qq38 qq75
                                               have qq78 := Cash.Proof.both _ _ _ _ _ _ _ qq74 qq76 (@Cash.Proof.azl ℝ qq2 qq77)
                                               have qq79 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq71) qq77
                                               let qq81 := rexp h - 1 - h
                                               have qq82 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have qq83 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq2) qq82
                                               have qq84 := @Cash.Proof.ajs ℝ qq2 qq52 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                               have qq85 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (rexp h)) qq83 qq84
                                               have qq86 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node qq38 qq52)
                                               have qq87 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq2 qq52 qq38) qq86
                                               have qq88 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have qq89 := @Cash.Proof.cLeaf ℝ qq2 qq32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have qq90 := @Cash.Proof.cLeaf ℝ qq2 qq23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have qq91 := Cash.Proof.both _ _ _ _ _ _ _ qq89 qq90 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                               have qq92 := Cash.Proof.both _ _ _ _ _ _ _ qq88 qq91 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                               have qq93 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq85 qq34 qq87) qq92
                                               have qq94 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (|qq81|)) qq93 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                               have qq95 := And.left (And.right (@Cash.Rules.abs_rule ℝ qq2 qq81))
                                               have qq96 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq94 qq95
                                               have qq97 := @Cash.Proof.cLeaf ℝ qq2 qq13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               let qq98 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq13
                                               have qq99 := @Cash.Proof.normNeg ℝ _ qq12 qq14 qq98 (@Cash.Proof.normAtom ℝ qq2 qq12) qq97
                                               have qq100 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq60) qq98
                                               have qq101 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 δ) qq99 qq100
                                               have qq102 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq101 hl
                                               let qq103 := Cash.Proof.pre |qq81| 1 Cash.Proof.eps
                                               have qq104 := @Cash.Proof.cLeaf ℝ qq2 qq103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have qq105 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 (|qq81|)) qq104
                                               have qq106 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq59) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq103)
                                               have qq107 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq56 qq58) qq105 qq106
                                               have qq108 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq107 hl'
                                               have qq109 := Cash.Proof.hadd _ _ _ _ _ qq102 qq108 (@Cash.Proof.both ℝ _ _ qq98 _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.ajs ℝ _ qq98 _) (@Cash.Proof.aj ℝ _ _ _))
                                               have qq110 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq96 qq109 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.both ℝ _ _ _ _ qq98 _ _ _ qq104
                                                 (@Cash.Proof.ajs ℝ _ _ qq98) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                               have qq111 := @Cash.Proof.cLeaf ℝ qq2 qq60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have qq112 := @Cash.Proof.cLeaf ℝ qq2 qq59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have qq113 := Cash.Proof.both _ _ _ _ _ _ _ qq111 qq112 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                               have qq114 := Cash.Proof.left1 _ _ _ _ _ qq113 (@Cash.Proof.azr ℝ qq2 qq36)
                                               have qq115 := Cash.Proof.both _ _ _ _ _ _ _ qq88 qq114 (@Cash.Proof.azl ℝ qq2 qq36)
                                               let qq116 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq23
                                               have qq117 := @Cash.Proof.left0 ℝ _ qq52 qq39 qq116 Cash.Proof.z qq39 qq90 (@Cash.Proof.azl ℝ qq2 qq39)
                                               have qq118 := @Cash.Proof.both ℝ _ qq38 qq75 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq32) qq116 Cash.Proof.z qq39 qq39 qq89 qq117 (@Cash.Proof.azl ℝ qq2 qq39)
                                               have qq119 := @Cash.Proof.right1 ℝ _ qq98 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq32) qq116) qq77 qq39 (Cash.Proof.node qq98 qq39) qq118 (@Cash.Proof.aj ℝ qq2 qq98 qq39)
                                               have qq120 := Cash.Proof.both _ _ _ _ _ _ _ qq115 qq119 (@Cash.Proof.aj ℝ _ qq36 _)
                                               have qq123 := fun (qq1 : ¬(1 - y) * (rexp h - 1) ≤ h ^ 2 + δ) => have qq67 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq66 (@Cash.Proof.negLE ℝ _ _ _ qq1) :);
                                                 have qq80 := (Cash.Proof.hadd _ _ _ _ _ qq45 qq67 (Cash.Proof.both _ _ _ _ _ _ _ qq73 qq78 qq79) :);
                                                 have qq121 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq80 qq110 qq120 :); have qq122 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq20 qq121
                                                 (@Cash.Proof.both ℝ _ _ _ qq36 _ _ _ _ qq5 (@Cash.Proof.both ℝ _ qq14 qq15 qq98 qq39 _ _ _ qq97 (@Cash.Proof.cLeaf ℝ _ qq9 _ _ rfl) (@Cash.Proof.azl ℝ qq2 Cash.Proof.z))
                                                 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)) :); (Cash.Proof.hfalse qq122 :)
                                               exact Classical.byContradiction qq123)
    have he : h ≤ 2*(exp h-1) := by (set_option backward.isDefEq.respectTransparency false in
                                     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                     let qq3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                     have qq4 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have qq5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq3) qq4
                                     let qq6 := Cash.Proof.pre (rexp h) 1 Cash.Proof.eps
                                     have qq7 := @Cash.Proof.ajs ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq6) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                     have qq8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (rexp h)) qq5 qq7
                                     have qq9 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                     have qq10 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq6) rfl
                                     let qq11 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq6
                                     have qq12 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) qq11
                                     have qq13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq3 2) qq8 (Cash.Proof.mulR _ _ _ _ _ _ qq9 qq10 qq12)
                                     have qq14 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have qq15 := @Cash.Proof.cLeaf ℝ qq3 qq6 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                     have qq16 := Cash.Proof.both _ _ _ _ _ _ _ qq14 qq15 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                     have qq17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 h) (Cash.Proof.normNeg _ _ _ qq13 qq16) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                     have qq19 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq3 h)
                                     have qq20 := Cash.Proof.preB h _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps)
                                     have qq21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq20 rfl
                                     let qq22 := rexp h - 1 - h
                                     let qq23 := Cash.Proof.pre |qq22| 1 Cash.Proof.eps
                                     have qq24 := @Cash.Proof.cLeaf ℝ qq3 qq23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have qq25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 (|qq22|)) qq24
                                     let qq26 := Cash.Proof.pre h 2 Cash.Proof.eps
                                     have qq27 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq26) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq23)
                                     have qq28 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq19 qq21) qq25 qq27
                                     have qq29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq28 hl'
                                     have qq30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq26) rfl
                                     have qq31 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq23) (@Eq.refl Bool true)
                                     let qq32 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq26
                                     have qq33 := @Cash.Proof.aj ℝ qq3 qq32 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq23)
                                     have qq34 := Cash.Proof.hmul _ _ _ _ _ qq29 (@Cash.Proof.hpos ℝ qq3 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq30 qq31 qq33)
                                     let qq35 := Cash.Proof.pre h 1 Cash.Proof.eps
                                     have qq36 := @Cash.Proof.cLeaf ℝ qq3 qq35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have qq37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 h) qq36
                                     have qq38 := Cash.Proof.normSub _ _ _ _ _ qq8 qq37 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                     have qq39 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have qq40 := @Cash.Proof.cLeaf ℝ qq3 qq35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have qq41 := Cash.Proof.both _ _ _ _ _ _ _ qq39 qq40 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                     have qq42 := @Cash.Proof.cLeaf ℝ qq3 qq6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have qq43 := Cash.Proof.both _ _ _ _ _ _ _ qq41 qq42 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                     have qq44 := Cash.Proof.both _ _ _ _ _ _ _ qq4 qq36 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                     have qq45 := @Cash.Proof.cLeaf ℝ qq3 qq6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have qq46 := Cash.Proof.both _ _ _ _ _ _ _ qq44 qq45 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                     have qq47 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ qq38 qq43) qq46
                                     have qq48 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (|qq22|)) qq47 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
                                       (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                     have qq49 := And.right (And.right (@Cash.Rules.abs_rule ℝ qq3 qq22))
                                     have qq50 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq48 (And.left qq49)
                                     have qq51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq6) rfl
                                     have qq52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq35) rfl
                                     have qq53 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                     have qq54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq23) rfl
                                     let qq55 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq23
                                     have qq56 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) qq55
                                     let qq57 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) qq55
                                     let qq58 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq35
                                     have qq59 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq53 qq54 qq56) qq52 (@Cash.Proof.aj ℝ qq3 qq57 qq58)
                                     have qq60 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node qq57 qq58) qq11
                                     have qq61 := Cash.Proof.hmul _ _ _ _ _ qq50 (@Cash.Proof.hpos ℝ qq3 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq59 qq51 qq60)
                                     have qq62 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) qq32
                                     have qq63 := @Cash.Proof.cLeaf ℝ qq3 qq23 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have qq64 := @Cash.Proof.left1 ℝ _ qq32 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq23) qq55 Cash.Proof.z qq32 qq63 (@Cash.Proof.azr ℝ qq3 qq32)
                                     let qq65 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) qq32
                                     have qq66 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq64 qq62) (@Cash.Proof.aj ℝ qq3 qq65 qq58)
                                     have qq67 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node qq65 qq58) qq11
                                     have qq68 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq34 qq61 (Cash.Proof.right0 _ _ _ _ _ qq66 qq67)
                                     have qq69 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                     have qq70 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ qq3 2) qq69
                                     have qq71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                     have qq72 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ qq3) qq70 qq71
                                     let qq73 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq35
                                     have qq74 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) qq73
                                     have qq75 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ qq3 1 2) qq72) qq37 qq74
                                     have qq76 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq75 hs
                                     have qq77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                     have qq78 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq58
                                     have qq79 := Cash.Proof.hmul _ _ _ _ _ qq76 (@Cash.Proof.hpos ℝ qq3 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq77 qq52 qq78)
                                     have qq80 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq3) (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                     have qq81 := @Cash.Proof.azr ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq35)
                                     have qq82 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 h) qq80 qq81
                                     have qq83 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq82 hp
                                     have qq84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq35) rfl
                                     have qq85 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) qq20 rfl
                                     have qq86 := @Cash.Proof.ajs ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq35) (Cash.Proof.leaf ⟨0, 2, 0⟩ qq26)
                                     have qq87 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ qq79 qq83 (Cash.Proof.mulL _ _ _ _ _ _ qq84 qq85 qq86)
                                     have qq88 := @Cash.Proof.cLeaf ℝ qq3 qq26 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                     have qq89 := @Cash.Proof.azr ℝ qq3 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                     have qq90 := @Cash.Proof.aLeaf ℝ qq3 qq35 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have qq91 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) qq73
                                     have qq92 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq88 qq89) qq90 qq91
                                     have qq93 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) qq73) qq11
                                     have qq94 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq68 qq87 (Cash.Proof.left0 _ _ _ _ _ qq92 qq93)
                                     have qq96 := fun (qq1 : ¬h ≤ 2 * (rexp h - 1)) => have qq18 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq17 (Cash.Proof.negLE _ _ _ qq1) :);
                                       have qq95 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq18 qq94 (@Cash.Proof.both ℝ _ _ _ _ qq11 _ _ _ (@Cash.Proof.both ℝ _ _ _ _ qq73 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) qq36
                                       (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ qq6 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) :); (Cash.Proof.hfalse qq95 :)
                                     exact Classical.byContradiction qq96)
    (set_option backward.isDefEq.respectTransparency false in
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let qq3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have qq4 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq3) qq4
     let qq6 := Cash.Proof.pre (rexp h) 1 Cash.Proof.eps
     let qq7 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq6
     have qq8 := @Cash.Proof.ajs ℝ qq3 qq7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have qq9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (rexp h)) qq5 qq8
     have qq10 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
     have qq11 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq6) rfl
     have qq12 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq6)
     have qq13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq3 2) qq9 (Cash.Proof.mulR _ _ _ _ _ _ qq10 qq11 qq12)
     let qq14 := Cash.Proof.pre h 1 Cash.Proof.eps
     have qq15 := @Cash.Proof.cLeaf ℝ qq3 qq14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 h) qq15
     have qq17 := Cash.Proof.normSub _ _ _ _ _ qq13 qq16 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have qq18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq17 he
     have qq19 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
     have qq20 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq3 qq14) rfl
     have qq21 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq6) rfl
     have qq22 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq14) qq7
     let qq23 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ qq14) qq7
     have qq24 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq23
     have qq25 := Cash.Proof.mulL _ _ _ _ _ _ qq19 (Cash.Proof.mulL _ _ _ _ _ _ qq20 qq21 qq22) qq24
     have qq26 := Cash.Proof.hmul _ _ _ _ _ qq18 (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 1⟩) rfl) qq25
     let qq27 := Cash.Proof.pre y 1 Cash.Proof.eps
     have qq28 := @Cash.Proof.cLeaf ℝ qq3 qq27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 y) qq28
     have qq30 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq27)
     have qq31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq3) qq29 qq30
     have qq32 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq31 hy
     have qq33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq3 qq14) rfl
     have qq34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq6) rfl
     have qq35 := Cash.Proof.preL h _ _ _ 1 (@Cash.Proof.epsL ℝ qq3 qq27)
     have qq36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) qq35 rfl
     have qq37 := Cash.Proof.preR y _ _ _ 1 (@Cash.Proof.epsR ℝ qq3 qq6)
     have qq38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq37 rfl
     have qq39 := Cash.Proof.mulL _ _ _ _ _ _ qq36 qq38 (@Cash.Proof.ajs ℝ _ _ _)
     let qq40 := Cash.Proof.pre y 1 qq6
     let qq41 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq40
     let qq42 := Cash.Proof.pre h 1 qq27
     let qq43 := Cash.Proof.node qq41 (Cash.Proof.leaf ⟨1, 0, 1⟩ qq42)
     have qq44 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq33 qq34 qq22) qq39 (@Cash.Proof.ajs ℝ qq3 qq23 qq43)
     have qq45 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
     have qq46 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq27) rfl
     let qq47 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq27
     have qq48 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq47
     let qq49 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq47
     let qq50 := Cash.Proof.node qq43 qq23
     have qq51 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ qq45 qq46 qq48) qq44 (@Cash.Proof.aj ℝ qq3 qq49 qq50)
     have qq52 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ qq26 qq32 qq51
     have qq53 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq3 h)
     have qq54 := Cash.Proof.preB h _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps)
     have qq55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq54 rfl
     let qq56 := Cash.Proof.pre h 2 Cash.Proof.eps
     let qq57 := Cash.Proof.pre δ 1 Cash.Proof.eps
     have qq58 := @Cash.Proof.ajs ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq56) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq57)
     have qq59 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq53 qq55) (@Cash.Proof.normAtom ℝ qq3 δ) qq58
     have qq60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
     have qq61 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq27) rfl
     have qq62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq6) rfl
     have qq63 := Cash.Proof.preL y _ _ _ 1 (@Cash.Proof.epsL ℝ qq3 qq6)
     have qq64 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq63 rfl
     have qq65 := Cash.Proof.mulL _ _ _ _ _ _ qq62 qq64 (@Cash.Proof.ajs ℝ qq3 qq7 qq41)
     have qq66 := @Cash.Proof.aj ℝ qq3 qq49 (Cash.Proof.node qq41 qq7)
     have qq67 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq60 qq61 qq48) qq65 qq66
     have qq68 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq69 := Cash.Proof.both _ _ _ _ _ _ _ qq68 qq28 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq70 := @Cash.Proof.cLeaf ℝ qq3 qq40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq71 := @Cash.Proof.cLeaf ℝ qq3 qq6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq72 := Cash.Proof.both _ _ _ _ _ _ _ qq70 qq71 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq73 := Cash.Proof.both _ _ _ _ _ _ _ qq69 qq72 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq74 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normMul _ _ _ _ _ qq31 qq9 qq67) qq73
     have qq75 := Cash.Proof.normSub _ _ _ _ _ qq59 qq74 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have qq76 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq75 hx
     have qq77 := @Cash.Proof.ajs ℝ qq3 qq47 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have qq78 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 y) qq5 qq77
     have qq79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq14) rfl
     have qq80 := Cash.Proof.preR h _ _ _ 1 (@Cash.Proof.epsR ℝ qq3 qq27)
     have qq81 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq80 rfl
     have qq82 := Cash.Proof.mulL _ _ _ _ _ _ qq79 qq81 (@Cash.Proof.ajs ℝ _ _ _)
     have qq83 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.normNeg _ _ _ qq78 qq69) (@Cash.Proof.normAtom ℝ qq3 h) qq82
     have qq84 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq57) rfl
     have qq85 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq56) rfl
     have qq86 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq57) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq56)
     have qq87 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq3 2) qq59 (Cash.Proof.mulR _ _ _ _ _ _ qq84 qq85 qq86)
     have qq88 := @Cash.Proof.cLeaf ℝ qq3 qq57 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have qq89 := @Cash.Proof.cLeaf ℝ qq3 qq56 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have qq90 := Cash.Proof.both _ _ _ _ _ _ _ qq88 qq89 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq91 := Cash.Proof.normSub _ _ _ _ _ qq83 (Cash.Proof.normNeg _ _ _ qq87 qq90) (@Cash.Proof.ajs ℝ _ _ _)
     have qq93 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq57) rfl
     have qq94 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq56) rfl
     have qq95 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq57) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq56)
     have qq96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq3 qq42) rfl
     have qq97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq3 qq14) rfl
     have qq98 := Cash.Proof.mulL _ _ _ _ _ _ qq96 qq97 (@Cash.Proof.aj ℝ _ _ _)
     let qq99 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq42
     let qq100 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq14
     have qq101 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq57) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq56)) (Cash.Proof.node qq99 qq100)
     have qq102 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq93 qq94 qq95) qq98 qq101
     have qq104 := @Cash.Proof.cLeaf ℝ qq3 qq57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq105 := @Cash.Proof.cLeaf ℝ qq3 qq56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq106 := Cash.Proof.both _ _ _ _ _ _ _ qq104 qq105 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     let qq107 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq27)
     have qq108 := Cash.Proof.left1 _ _ _ _ _ qq106 (@Cash.Proof.azr ℝ qq3 qq107)
     have qq109 := @Cash.Proof.ajs ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq6) qq100
     let qq110 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq40
     let qq111 := Cash.Proof.node qq110 qq99
     let qq112 := Cash.Proof.node qq100 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq6)
     have qq113 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq3 qq110 qq99) qq109 (@Cash.Proof.aj ℝ qq3 qq111 qq112)
     let qq114 := Cash.Proof.node qq111 qq112
     have qq115 := Cash.Proof.both _ _ _ _ _ _ _ qq108 qq113 (@Cash.Proof.aj ℝ qq3 qq107 qq114)
     have qq117 := @Cash.Proof.cLeaf ℝ qq3 qq14 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have qq118 := Cash.Proof.both _ _ _ _ _ _ _ qq117 qq71 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq119 := @Cash.Proof.cLeaf ℝ qq3 qq42 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have qq120 := Cash.Proof.both _ _ _ _ _ _ _ qq70 qq119 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq121 := Cash.Proof.both _ _ _ _ _ _ _ qq120 qq118 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq122 := @Cash.Proof.both ℝ _ qq49 qq50 qq107 qq114 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq69 qq121 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq124 := fun (qq1 : ¬-(y - 1) * h ≤ 2 * (h ^ 2 + δ)) => have qq92 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq91 (@Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq103 := (Cash.Proof.hmul _ _ _ _ _ qq92 (@Cash.Proof.hpos ℝ qq3
       (⟨1, 0, 1⟩) rfl) qq102 :); have qq116 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq76 qq103 qq115 :); have qq123 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq52 qq116 qq122 :); (Cash.Proof.hfalse qq123 :)
     exact Classical.byContradiction qq124)

variable [NumberField K] [IsGalois ℚ K]

set_option maxHeartbeats 4000000 in
lemma err_wave :
    ∃ C M : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
    |err K t - ((waves K (exp (-t))).re + M)| ≤ C * exp (-t) * (1+t) := by
  have hd : 0 < d K/2 := by (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 qi2 _
                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                             let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                             have q4 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                             have q5 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q4
                             let q6 := Cash.Proof.pre (d K) 1 Cash.Proof.eps
                             have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                             have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (d K)) q5 q7
                             have q9 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                             have q10 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 (d K) 2) q8) q9
                             have q11 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 1⟩ q6)
                             have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q10 q11
                             have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                             have q15 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                             have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (d K)) q14 q15
                             have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 (@d_pos _ _ qi2)
                             have q18 := Cash.Proof.hmul _ _ _ _ _ q17 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q7
                             have q19 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                             have q21 := fun (q1 : ¬0 < d K / 2) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (Cash.Proof.negLT _ _ _ q1) :); have q20 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q13 q18 q19 :);
                               (Cash.Proof.hfalse q20 :)
                             exact Classical.byContradiction q21)
  obtain ⟨A,hA,h⟩ := arch_small (k := k K) (by (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1 qi2 _
                                                let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                let q5 : ℝ := Cash.Proof.pre (Nat.cast (k K)) 1 Cash.Proof.eps
                                                have q6 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast (k K))) q6
                                                have q8 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                                have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 1) q7 q8
                                                have q10 := fun (q2 : k K = 1) => have q4 := (@Cash.Proof.sendCmp ℝ q3 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.eq (k K) 1 q2 :); (Cash.Proof.certify _ _ _ _ q9 q4 :)
                                                have q14 := fun (q11 : k K = 2) => have q12 := (@Cash.Proof.sendCmp ℝ q3 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.eq (k K) 2 q11 :);
                                                  (Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 2) q7 (@Cash.Proof.aj ℝ _ _ _)) q12 :)
                                                have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                have q17 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
                                                have q18 := Cash.Proof.mulL _ _ _ _ _ _ q16 q17 (@Cash.Proof.aj ℝ _ _ _)
                                                have q20 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                have q27 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q26
                                                have q28 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                have q29 := Cash.Proof.mulL _ _ _ _ _ _ q28 q17 (@Cash.Proof.aj ℝ _ _ _)
                                                have q30 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                have q31 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                                                have q36 := fun (q1 : ¬0 < k K) => have q21 := (@Cash.Proof.sendCmp ℝ q3 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge (k K) 0 (Cash.Proof.negLT _ _ _ q1) :);
                                                  have q22 := (Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normNatZero ℝ _) q7 (@Cash.Proof.azl ℝ _ _)) q21 :); have q24 := (fun
                                                  (q15 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5))) => have q19 := (Cash.Proof.hadd _ _ _ _ _
                                                  (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (Cash.Proof.heqMul _ _ _ q15 q18) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :);
                                                  have q23 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q22 q19 q20 :); (Cash.Proof.hfalse q23 :) :); have q34 := (fun (q25 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node
                                                  (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5))) => have q32 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q27 (Cash.Proof.heqMul _ _ _ q25 q29)
                                                  (Cash.Proof.right0 _ _ _ _ _ q30 q31) :); have q33 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q22 q32 q20 :); (Cash.Proof.hfalse q33 :) :);
                                                  (Or.elim (Or.imp q10 q14 (@k_cases _ _ qi2)) q24 q34 :)
                                                exact Classical.byContradiction q36))
  refine ⟨1 + |offsetTerm K| + d K/2 * A,
    -(offsetTerm K + d K/2 * arch (k K) 0), by positivity, fun t ht ↦ ?_⟩
  have hx : exp (-t) ∈ Ioc 0 1 := ⟨exp_pos _, exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
  rw [explicit K hx, Complex.ofReal_re, log_exp]
  have he := h _ (Ioc_subset_Icc_self hx)
  rw [log_exp, abs_neg, abs_of_nonneg ht] at he
  have hm := (abs_le.mp he)
  rw [abs_le]
  constructor <;> (first
                   | (set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1 qi2 _
                      let q2 := offsetTerm K
                      have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      let q4 := rexp (-t)
                      let q5 := arch (k K) q4
                      let q6 := ramps K q4
                      let q7 := err K t - ((1 - q4) * -t + q2 * (1 - q4) + d K / 2 * q5 + q6 + -(q2 + d K / 2 * arch (k K) 0))
                      let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                      have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                      let q10 := Cash.Proof.pre t 1 Cash.Proof.eps
                      have q11 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
                      have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 t) q9 q11
                      have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 ht
                      have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z))
                        (@Cash.Proof.azr ℝ _ _)) (And.left (@Cash.Rules.abs_rule ℝ q8 q2))
                      have q15 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q4) q9 (@Cash.Proof.azr ℝ _ _)) (And.left hx)
                      let q16 := Cash.Proof.pre |q2| 1 Cash.Proof.eps
                      have q17 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q16)
                      have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
                      let q19 := Cash.Proof.pre q4 1 q16
                      have q20 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q19)
                      have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 (@Eq.refl Bool true)
                      have q22 := Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ q13 (Cash.Proof.hmul _ _ _ _ _ q14 q15 q18) q21
                      have q23 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                      have q24 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q8 2) q23
                      have q25 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (d K) 1 Cash.Proof.eps)
                      have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q25 rfl
                      have q27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (d K)) q24 q26
                      have q28 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre A 1 Cash.Proof.eps)
                      have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (Cash.Proof.preL (d K) _ _ _ 1 q28) rfl
                      have q30 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q8 (d K) 2) q27) (@Cash.Proof.normAtom ℝ q8 A) q29
                      have q31 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) (@Cash.Proof.normAtom ℝ q8 (|q2|)) (@Cash.Proof.aj ℝ _ _ _)
                      let q32 := Cash.Proof.pre (d K) 1 (Cash.Proof.pre A 1 Cash.Proof.eps)
                      let q33 := Cash.Proof.leaf ⟨1, 0, 1⟩ q32
                      have q34 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q33
                      let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
                      have q36 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q33) q35
                      have q37 := Cash.Proof.normAdd _ _ _ _ _ q31 q30 (Cash.Proof.left0 _ _ _ _ _ q34 q36)
                      let q38 := Cash.Proof.pre q4 1 Cash.Proof.eps
                      have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q38) rfl
                      have q40 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q32)
                      have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q40 rfl
                      let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
                      let q43 := Cash.Proof.pre q4 1 q32
                      let q44 := Cash.Proof.leaf ⟨1, 0, 1⟩ q43
                      have q45 := Cash.Proof.mulL _ _ _ _ _ _ q39 q41 (@Cash.Proof.ajs ℝ q8 q42 q44)
                      have q46 := Cash.Proof.mulL _ _ _ _ _ _ q45 q18 (@Cash.Proof.aj ℝ _ _ _)
                      have q47 := Cash.Proof.normMul _ _ _ _ _ q37 (@Cash.Proof.normAtom ℝ q8 q4) q46
                      have q48 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q38)
                      have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                      have q50 := @Cash.Proof.preR ℝ _ t q43 Cash.Proof.eps q43 1 (@Cash.Proof.epsR ℝ q8 q43)
                      have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q50 (@Eq.refl Bool true)
                      let q52 := Cash.Proof.pre t 1 q43
                      let q53 := Cash.Proof.leaf ⟨1, 0, 1⟩ q52
                      let q54 := Cash.Proof.pre t 1 q38
                      let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ q54
                      have q56 := Cash.Proof.mulL _ _ _ _ _ _ q51 q49 (@Cash.Proof.ajs ℝ q8 q53 q55)
                      have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q8 q43) rfl
                      have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q38) rfl
                      let q59 := Cash.Proof.node q44 q42
                      have q60 := @Cash.Proof.mulL ℝ _ q44 q42 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q44 q42 q59 q57 q58 (@Cash.Proof.aj ℝ q8 q44 q42)
                      have q61 := @Cash.Proof.aj ℝ q8 q59 (Cash.Proof.node q55 q53)
                      have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q19) (@Eq.refl Bool true)
                      have q63 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q19)
                      have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 rfl
                      let q65 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
                      let q66 := Cash.Proof.pre t 1 q19
                      let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ q66
                      have q68 := Cash.Proof.mulR _ _ _ _ _ _ q62 q64 (@Cash.Proof.aj ℝ q8 q65 q67)
                      have q69 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q60 q56 q61) q68 (@Cash.Proof.aj ℝ _ _ _)
                      have q70 := Cash.Proof.normMul _ _ _ _ _ q47 (@Cash.Proof.normAdd ℝ _ _ t _ _ _ (@Cash.Proof.normOne ℝ q8) (@Cash.Proof.normAtom ℝ q8 t) (@Cash.Proof.aj ℝ _ _ _)) q69
                      have q71 := @Cash.Proof.cLeaf ℝ q8 q43 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                      have q72 := @Cash.Proof.cLeaf ℝ q8 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let q73 := Cash.Proof.leaf ⟨0, 1, 1⟩ q43
                      let q74 := Cash.Proof.leaf ⟨0, 1, 0⟩ q38
                      have q75 := @Cash.Proof.both ℝ _ q44 q42 q73 q74 Cash.Proof.z Cash.Proof.z Cash.Proof.z q71 q72 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                      have q76 := @Cash.Proof.cLeaf ℝ q8 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q77 := @Cash.Proof.cLeaf ℝ q8 q52 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                      let q78 := Cash.Proof.leaf ⟨0, 1, 0⟩ q54
                      let q79 := Cash.Proof.leaf ⟨0, 1, 1⟩ q52
                      have q80 := @Cash.Proof.both ℝ _ q55 q53 q78 q79 Cash.Proof.z Cash.Proof.z Cash.Proof.z q76 q77 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                      have q81 := Cash.Proof.both _ _ _ _ _ _ _ q75 q80 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                      have q82 := @Cash.Proof.cLeaf ℝ q8 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q83 := @Cash.Proof.cLeaf ℝ q8 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let q84 := Cash.Proof.leaf ⟨0, 1, 0⟩ q19
                      let q85 := Cash.Proof.leaf ⟨0, 1, 0⟩ q66
                      have q86 := @Cash.Proof.both ℝ _ q65 q67 q84 q85 Cash.Proof.z Cash.Proof.z Cash.Proof.z q82 q83 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                      have q87 := Cash.Proof.both _ _ _ _ _ _ _ q81 q86 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                      have q88 := @Cash.Proof.cLeaf ℝ q8 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q89 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 t) q88
                      have q90 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q4) q72
                      have q91 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q74
                      have q92 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) q90 q91
                      have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q8 q10) rfl
                      have q94 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                      let q95 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                      have q96 := Cash.Proof.mulL _ _ _ _ _ _ q93 q94 (@Cash.Proof.ajs ℝ q8 q95 q55)
                      let q97 := Cash.Proof.pre q2 1 Cash.Proof.eps
                      have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q97) rfl
                      have q99 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q97)
                      have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q99 rfl
                      let q101 := Cash.Proof.leaf ⟨1, 0, 0⟩ q97
                      let q102 := Cash.Proof.pre q4 1 q97
                      let q103 := Cash.Proof.leaf ⟨0, 1, 0⟩ q102
                      have q104 := Cash.Proof.mulR _ _ _ _ _ _ q98 q100 (@Cash.Proof.ajs ℝ q8 q101 q103)
                      have q105 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) q92 q104
                      have q106 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q92 q89 q96) q105 (@Cash.Proof.aj ℝ _ _ _)
                      let q107 := Cash.Proof.pre q5 1 Cash.Proof.eps
                      have q108 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q107)
                      have q109 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q108 (@Eq.refl Bool true)
                      have q110 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q8 (d K) 2) q27) (@Cash.Proof.normAtom ℝ q8 q5) q109
                      have q111 := Cash.Proof.normAdd _ _ _ _ _ q106 q110 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                      let q112 := Cash.Proof.pre q6 1 Cash.Proof.eps
                      let q113 := Cash.Proof.leaf ⟨1, 0, 0⟩ q112
                      let q114 := Cash.Proof.node q113 q101
                      have q115 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q101 q113) (@Cash.Proof.aj ℝ q8 q103 q114)
                      let q116 := Cash.Proof.pre (d K) 1 q107
                      let q117 := Cash.Proof.leaf ⟨1, 0, 1⟩ q116
                      let q118 := Cash.Proof.node q103 q114
                      have q119 := Cash.Proof.left1 _ _ _ _ _ q115 (@Cash.Proof.aj ℝ q8 q117 q118)
                      have q120 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q55 q95) (Cash.Proof.node q117 q118)
                      have q121 := Cash.Proof.normAdd _ _ _ _ _ q111 (@Cash.Proof.normAtom ℝ q8 q6) (Cash.Proof.left1 _ _ _ _ _ q119 q120)
                      let q122 := Cash.Proof.pre (arch (k K) 0) 1 Cash.Proof.eps
                      have q123 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q122)
                      have q124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q123 rfl
                      have q125 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q8 (d K) 2) q27) (@Cash.Proof.normAtom ℝ q8 (arch (k K) 0)) q124
                      have q126 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) q125 (@Cash.Proof.ajs ℝ _ q101 _)
                      have q127 := @Cash.Proof.cLeaf ℝ q8 q97 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let q128 := Cash.Proof.pre (d K) 1 q122
                      have q129 := @Cash.Proof.cLeaf ℝ q8 q128 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                      have q130 := Cash.Proof.both _ _ _ _ _ _ _ q129 q127 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                      have q131 := @Cash.Proof.left1 ℝ _ q113 q101 (Cash.Proof.leaf ⟨0, 1, 0⟩ q97) Cash.Proof.z q113 q127 (@Cash.Proof.azr ℝ q8 q113)
                      have q132 := Cash.Proof.left1 _ _ _ _ _ q131 (@Cash.Proof.aj ℝ q8 q103 q113)
                      let q133 := Cash.Proof.node q103 q113
                      have q134 := Cash.Proof.left1 _ _ _ _ _ q132 (@Cash.Proof.aj ℝ q8 q117 q133)
                      let q135 := Cash.Proof.leaf ⟨0, 1, 1⟩ q128
                      let q136 := Cash.Proof.node q55 q135
                      have q137 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q55 q135) (@Cash.Proof.aj ℝ q8 q136 q95)
                      have q138 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q136 q95) (Cash.Proof.node q117 q133)
                      have q139 := Cash.Proof.normAdd _ _ _ _ _ q121 (Cash.Proof.normNeg _ _ _ q126 q130) (Cash.Proof.both _ _ _ _ _ _ _ q137 q134 q138)
                      have q140 := @Cash.Proof.cLeaf ℝ q8 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q141 := @Cash.Proof.cLeaf ℝ q8 q128 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                      let q142 := Cash.Proof.leaf ⟨1, 0, 1⟩ q128
                      have q143 := @Cash.Proof.both ℝ _ q55 q135 q78 q142 Cash.Proof.z Cash.Proof.z Cash.Proof.z q76 q141 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                      have q144 := Cash.Proof.both _ _ _ _ _ _ _ q143 q140 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                      have q145 := @Cash.Proof.cLeaf ℝ q8 q116 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                      have q146 := @Cash.Proof.cLeaf ℝ q8 q102 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q147 := @Cash.Proof.cLeaf ℝ q8 q112 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let q148 := Cash.Proof.leaf ⟨1, 0, 0⟩ q102
                      let q149 := Cash.Proof.leaf ⟨0, 1, 0⟩ q112
                      have q150 := @Cash.Proof.both ℝ _ q103 q113 q148 q149 Cash.Proof.z Cash.Proof.z Cash.Proof.z q146 q147 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                      have q151 := Cash.Proof.both _ _ _ _ _ _ _ q145 q150 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                      have q152 := Cash.Proof.both _ _ _ _ _ _ _ q144 q151 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                      let q153 := Cash.Proof.node q78 q142
                      have q154 := Cash.Proof.right1 _ _ _ _ _ q140 (@Cash.Proof.azr ℝ q8 q153)
                      have q155 := @Cash.Proof.right1 ℝ _ q148 q149 q113 Cash.Proof.z q148 q147 (@Cash.Proof.azr ℝ q8 q148)
                      let q156 := Cash.Proof.leaf ⟨0, 1, 1⟩ q116
                      have q157 := Cash.Proof.right1 _ _ _ _ _ q155 (@Cash.Proof.aj ℝ q8 q156 q148)
                      have q158 := @Cash.Proof.aj ℝ q8 q153 (Cash.Proof.node q156 q148)
                      have q159 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q6) q89 (@Cash.Proof.ajs ℝ q8 q113 q95)
                      have q160 := Cash.Proof.normSub _ _ _ _ _ q159 (Cash.Proof.normNeg _ _ _ q139 q152) (Cash.Proof.both _ _ _ _ _ _ _ q154 q157 q158)
                      have q161 := @Cash.Proof.cLeaf ℝ q8 q54 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q162 := Cash.Proof.both _ _ _ _ _ _ _ q161 q129 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                      have q163 := @Cash.Proof.cLeaf ℝ q8 q116 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                      have q164 := @Cash.Proof.cLeaf ℝ q8 q102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q165 := @Cash.Proof.both ℝ _ q156 q148 q117 q103 Cash.Proof.z Cash.Proof.z Cash.Proof.z q163 q164 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                      have q166 := @Cash.Proof.both ℝ _ q153 (Cash.Proof.node q156 q148) q136 (Cash.Proof.node q117 q103) Cash.Proof.z Cash.Proof.z Cash.Proof.z q162 q165 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                      have q167 := @Cash.Proof.right0 ℝ _ q55 q135 q78 Cash.Proof.z q135 q161 (@Cash.Proof.azl ℝ q8 q135)
                      let q168 := Cash.Proof.node q135 q79
                      have q169 := @Cash.Proof.left0 ℝ _ q78 q79 q136 q135 q168 q167 (@Cash.Proof.aj ℝ q8 q135 q79)
                      let q170 := Cash.Proof.node q73 q74
                      have q171 := Cash.Proof.left1 _ _ _ _ _ q169 (@Cash.Proof.aj ℝ q8 q170 q168)
                      let q172 := Cash.Proof.node q84 q117
                      let q173 := Cash.Proof.node q103 q85
                      have q174 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q84 q117) (@Cash.Proof.ajs ℝ q8 q85 q103) (@Cash.Proof.aj ℝ q8 q172 q173)
                      let q175 := Cash.Proof.node q172 q173
                      have q176 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q170 q168) q175
                      have q177 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q70 q87) (Cash.Proof.normNeg q7 _ _ q160 q166) (Cash.Proof.both _ _ _ _ _ _ _ q171 q174 q176)
                      have q179 := @Cash.Proof.right1 ℝ _ q73 q74 q42 Cash.Proof.z q73 q72 (@Cash.Proof.azr ℝ q8 q73)
                      have q180 := @Cash.Proof.right0 ℝ _ q170 q168 q42 q73 (Cash.Proof.node q73 q168) q179 (@Cash.Proof.aj ℝ q8 q73 q168)
                      have q181 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q73 q168) q175
                      have q183 := And.right (And.right (@Cash.Rules.abs_rule ℝ q8 q2))
                      have q184 := @Cash.Proof.cLeaf ℝ q8 q97 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q185 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNeg ℝ _ q2 q101 _ (@Cash.Proof.normAtom ℝ q8 q2) q127) q184
                      have q186 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (|q2|)) q185 (@Cash.Proof.aj ℝ q8 q35 q101)
                      have q187 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q186 (And.left q183)
                      have q188 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q16)
                      have q189 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q188 rfl
                      have q190 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q97)
                      have q191 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q190 rfl
                      have q192 := @Cash.Proof.mulR ℝ _ q35 q101 q42 q65 q148 (Cash.Proof.node q65 q148) q189 q191 (@Cash.Proof.aj ℝ q8 q65 q148)
                      have q193 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (d K) 1 Cash.Proof.eps))
                      have q194 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q8 (d K) 2) q27) q9 q193
                      have q195 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q194 hd
                      have q196 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
                      have q197 := Cash.Proof.hmul _ _ _ _ _ q195 (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q196
                      have q198 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre A 1 Cash.Proof.eps)
                      have q199 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q4 _ _ _ 1 q198) rfl
                      have q200 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 A) (@Cash.Proof.normAtom ℝ q8 q4) q199
                      let q201 := Cash.Proof.pre q4 1 (Cash.Proof.pre A 1 Cash.Proof.eps)
                      have q202 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q201) rfl
                      have q203 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q201)
                      have q204 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q203 rfl
                      have q205 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q201) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 q201))
                      have q206 := Cash.Proof.normMul _ _ _ _ _ q200 (@Cash.Proof.normAdd ℝ _ _ t _ _ _ (@Cash.Proof.normOne ℝ q8) (@Cash.Proof.normAtom ℝ q8 t) (@Cash.Proof.aj ℝ _ _ _)) (Cash.Proof.mulR _ _ _ _ _ _ q202 q204 q205)
                      have q207 := @Cash.Proof.cLeaf ℝ q8 q122 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q208 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (arch (k K) 0)) q207
                      let q209 := Cash.Proof.leaf ⟨1, 0, 0⟩ q107
                      let q210 := Cash.Proof.leaf ⟨0, 1, 0⟩ q122
                      have q211 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q5) q208 (@Cash.Proof.aj ℝ q8 q209 q210)
                      have q212 := @Cash.Proof.cLeaf ℝ q8 q107 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q213 := @Cash.Proof.cLeaf ℝ q8 q122 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q214 := @Cash.Proof.both ℝ _ q209 q210 (Cash.Proof.leaf ⟨0, 1, 0⟩ q107) (Cash.Proof.leaf ⟨1, 0, 0⟩ q122) Cash.Proof.z Cash.Proof.z Cash.Proof.z q212 q213 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                      have q215 := Cash.Proof.normSub _ _ _ _ _ q206 (Cash.Proof.normNeg _ _ _ q211 q214) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                        (@Cash.Proof.aj ℝ _ _ _))
                      have q216 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q215 (And.right hm)
                      have q217 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q108 rfl
                      have q218 := Cash.Proof.preR q4 _ _ _ 1 (Cash.Proof.preL (d K) _ _ _ 1 q28)
                      have q219 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q218 rfl
                      have q220 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q123 rfl
                      have q221 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR t _ _ _ 1 q218) rfl
                      let q222 := Cash.Proof.leaf ⟨1, 0, 0⟩ q128
                      let q223 := Cash.Proof.leaf ⟨1, 0, 0⟩ q52
                      have q224 := Cash.Proof.mulR _ _ _ _ _ _ q220 q221 (@Cash.Proof.aj ℝ q8 q222 q223)
                      let q225 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
                      let q226 := Cash.Proof.node q222 q223
                      have q227 := Cash.Proof.mulR _ _ _ _ _ _ q219 q224 (@Cash.Proof.aj ℝ q8 q225 q226)
                      have q228 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q116) (Cash.Proof.node q225 q226)
                      have q229 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q197 q216 (Cash.Proof.mulR _ _ _ _ _ _ q217 q227 q228)
                      have q230 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q8 q43) rfl
                      have q231 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q8 q128) (@Eq.refl Bool true)
                      have q232 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q8 q52) (@Eq.refl Bool true)
                      let q233 := Cash.Proof.node q142 q53
                      have q234 := @Cash.Proof.mulL ℝ _ q222 q223 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q142 q53 q233 q231 q232 (@Cash.Proof.aj ℝ q8 q142 q53)
                      have q235 := Cash.Proof.mulL _ _ _ _ _ _ q230 q234 (@Cash.Proof.aj ℝ q8 q44 q233)
                      have q236 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q116) (@Eq.refl Bool true)
                      have q237 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q44 q233) q156
                      have q238 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q229 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q235 q236 q237)
                      have q239 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q15 q187 q192) q238 (@Cash.Proof.right1 ℝ _ _ q156 _ _ _ (@Cash.Proof.left0 ℝ _ q65 q148 q156 _ _
                        (@Cash.Proof.aj ℝ _ q65 q156) (@Cash.Proof.aj ℝ _ _ q148)) (@Cash.Proof.aj ℝ _ _ _))
                      have q240 := @Cash.Proof.cLeaf ℝ q8 q43 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                      have q241 := @Cash.Proof.cLeaf ℝ q8 q52 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                      have q242 := @Cash.Proof.both ℝ _ q135 q79 q142 q53 Cash.Proof.z Cash.Proof.z Cash.Proof.z q141 q241 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                      have q243 := @Cash.Proof.both ℝ _ q73 q168 q44 q233 Cash.Proof.z Cash.Proof.z Cash.Proof.z q240 q242 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                      have q244 := @Cash.Proof.cLeaf ℝ q8 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q245 := @Cash.Proof.both ℝ _ q84 q117 q65 q156 Cash.Proof.z Cash.Proof.z Cash.Proof.z q244 q145 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                      have q246 := @Cash.Proof.left0 ℝ _ q103 q85 q148 Cash.Proof.z q85 q146 (@Cash.Proof.azl ℝ q8 q85)
                      have q247 := @Cash.Proof.both ℝ _ q172 q173 (Cash.Proof.node q65 q156) q148 Cash.Proof.z q85 q85 q245 q246 (@Cash.Proof.azl ℝ q8 q85)
                      have q248 := Cash.Proof.both _ _ _ _ _ _ _ q243 q247 (@Cash.Proof.azl ℝ q8 q85)
                      have q251 := fun (q1 : ¬-((1 + |q2| + d K / 2 * A) * q4 * (1 + t)) ≤ q7) => have q178 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q177 (@Cash.Proof.negLE ℝ _ _ q7 q1) :);
                        have q182 := (Cash.Proof.hadd _ _ _ _ _ q15 q178 (Cash.Proof.right0 _ _ _ _ _ q180 q181) :); have q249 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q182 q239 q248 :);
                        have q250 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q22 q249 q83 :); (Cash.Proof.hfalse q250 :)
                      exact Classical.byContradiction q251)
                   | (set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1 qi2 _
                      let q2 := rexp (-t)
                      let q3 := offsetTerm K
                      have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      let q5 := d K / 2
                      let q6 := arch (k K) q2
                      let q7 := ramps K q2
                      let q8 := arch (k K) 0
                      let q9 := err K t - ((1 - q2) * -t + q3 * (1 - q2) + q5 * q6 + q7 + -(q3 + q5 * q8))
                      let q10 := |q3|
                      let q11 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                      have q12 := @Cash.Proof.certify _ q11 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                        (@Cash.Proof.azr ℝ _ _)) (And.left hx)
                      have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q11) (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
                      let q14 := Cash.Proof.pre t 1 Cash.Proof.eps
                      let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                      have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 t) q13 (@Cash.Proof.azr ℝ q11 q15)
                      have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q16 ht
                      have q18 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q14)
                      have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
                      have q20 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q15
                      have q21 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q11 (⟨1, 0, 0⟩) rfl) q17 q20
                      let q22 := Cash.Proof.pre q2 1 Cash.Proof.eps
                      have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q22) rfl
                      have q24 := Cash.Proof.mulR _ _ _ _ _ _ q23 q19 (@Cash.Proof.ajs ℝ _ _ _)
                      have q25 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q12 q21 q24
                      have q26 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q11 Cash.Proof.eps) rfl
                      have q27 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q11 2) q26
                      have q28 := @Cash.Proof.epsR ℝ q11 (Cash.Proof.pre (d K) 1 Cash.Proof.eps)
                      have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q28 rfl
                      have q30 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 (d K)) q27 q29
                      have q31 := Eq.trans (@Cash.Rules.div_rule ℝ q11 (d K) 2) q30
                      let q32 := Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (d K) 1 Cash.Proof.eps)
                      have q33 := Cash.Proof.normSub _ _ _ _ _ q31 q13 (@Cash.Proof.azr ℝ q11 q32)
                      have q34 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q33 hd
                      have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                      have q36 := Cash.Proof.hmul _ _ _ _ _ q34 (@Cash.Proof.hpos ℝ q11 (⟨2, 0, 0⟩) rfl) q35
                      have q37 := Cash.Proof.preL A _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q22)
                      have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
                      have q39 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 A) (@Cash.Proof.normAtom ℝ q11 q2) q38
                      have q40 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q11) (@Cash.Proof.normAtom ℝ q11 t) q20
                      let q41 := Cash.Proof.pre A 1 q22
                      have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q41) rfl
                      have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL A _ _ _ 1 q18) rfl
                      let q44 := Cash.Proof.leaf ⟨1, 0, 0⟩ q41
                      let q45 := Cash.Proof.pre q2 1 q14
                      let q46 := Cash.Proof.pre A 1 q45
                      let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
                      have q48 := Cash.Proof.mulR _ _ _ _ _ _ q42 q43 (@Cash.Proof.ajs ℝ q11 q44 q47)
                      have q49 := @Cash.Proof.cLeaf ℝ q11 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q50 := @Cash.Proof.cLeaf ℝ q11 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let q51 := Cash.Proof.leaf ⟨0, 1, 0⟩ q46
                      let q52 := Cash.Proof.leaf ⟨0, 1, 0⟩ q41
                      have q53 := @Cash.Proof.both ℝ _ q47 q44 q51 q52 Cash.Proof.z Cash.Proof.z Cash.Proof.z q49 q50 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
                      have q54 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normMul _ _ _ _ _ q39 q40 q48) q53
                      have q55 := @Cash.Proof.cLeaf ℝ q11 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q56 := @Cash.Proof.cLeaf ℝ q11 q41 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q57 := @Cash.Proof.both ℝ _ q51 q52 q47 q44 Cash.Proof.z Cash.Proof.z Cash.Proof.z q55 q56 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
                      have q58 := @Cash.Proof.normNeg ℝ _ (-(A * q2 * (1 + t))) (Cash.Proof.node q51 q52) (Cash.Proof.node q47 q44) q54 q57
                      let q59 := Cash.Proof.pre q8 1 Cash.Proof.eps
                      have q60 := @Cash.Proof.cLeaf ℝ q11 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q61 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 q8) q60
                      let q62 := Cash.Proof.pre q6 1 Cash.Proof.eps
                      let q63 := Cash.Proof.leaf ⟨1, 0, 0⟩ q62
                      let q64 := Cash.Proof.leaf ⟨0, 1, 0⟩ q59
                      have q65 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q6) q61 (@Cash.Proof.aj ℝ q11 q63 q64)
                      let q66 := Cash.Proof.node q63 q64
                      have q67 := @Cash.Proof.aj ℝ q11 q47 (Cash.Proof.node q66 q44)
                      have q68 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q11 q66 q44) q67
                      have q69 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q65 q58 q68) (And.left hm)
                      have q70 := @Cash.Proof.preL ℝ _ (d K) Cash.Proof.eps q62 q62 1 (@Cash.Proof.epsL ℝ q11 q62)
                      have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 (@Eq.refl Bool true)
                      have q72 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q59)
                      have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q72 rfl
                      let q74 := Cash.Proof.pre (d K) 1 q62
                      let q75 := Cash.Proof.leaf ⟨1, 0, 0⟩ q74
                      let q76 := Cash.Proof.pre (d K) 1 q59
                      let q77 := Cash.Proof.leaf ⟨0, 1, 0⟩ q76
                      have q78 := Cash.Proof.mulR _ _ _ _ _ _ q71 q73 (@Cash.Proof.ajs ℝ q11 q75 q77)
                      have q79 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q41)
                      have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q79 rfl
                      let q81 := Cash.Proof.node q77 q75
                      let q82 := Cash.Proof.pre (d K) 1 q41
                      let q83 := Cash.Proof.leaf ⟨1, 0, 0⟩ q82
                      have q84 := Cash.Proof.mulR _ _ _ _ _ _ q78 q80 (@Cash.Proof.ajs ℝ q11 q81 q83)
                      have q85 := @Cash.Proof.preL ℝ _ (d K) Cash.Proof.eps q46 q46 1 (@Cash.Proof.epsL ℝ q11 q46)
                      have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 (@Eq.refl Bool true)
                      let q87 := Cash.Proof.pre (d K) 1 q46
                      have q88 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ q87) (Cash.Proof.node q83 q81)
                      have q89 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q36 q69 (Cash.Proof.mulR _ _ _ _ _ _ q86 q84 q88)
                      have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q11 q87) (@Eq.refl Bool true)
                      have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q11 q82) (@Eq.refl Bool true)
                      have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q11 q76) (@Eq.refl Bool true)
                      have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q11 q74) (@Eq.refl Bool true)
                      let q94 := Cash.Proof.leaf ⟨0, 1, 1⟩ q76
                      let q95 := Cash.Proof.leaf ⟨1, 0, 1⟩ q74
                      have q96 := Cash.Proof.mulL _ _ _ _ _ _ q92 q93 (@Cash.Proof.aj ℝ q11 q94 q95)
                      let q97 := Cash.Proof.leaf ⟨1, 0, 1⟩ q82
                      let q98 := Cash.Proof.node q94 q95
                      have q99 := Cash.Proof.mulL _ _ _ _ _ _ q91 q96 (@Cash.Proof.aj ℝ q11 q97 q98)
                      let q100 := Cash.Proof.leaf ⟨1, 0, 1⟩ q87
                      have q101 := @Cash.Proof.aj ℝ q11 q100 (Cash.Proof.node q97 q98)
                      have q102 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q89 (@Cash.Proof.hpos ℝ q11 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q90 q99 q101)
                      have q103 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q25 q102 (@Cash.Proof.both ℝ _ _ _ q100 _ _ _ _ (@Cash.Proof.ajs ℝ _ _ q100) (@Cash.Proof.right1 ℝ _ q97 q98 _ _ _ (@Cash.Proof.ajs ℝ _ _ q98)
                        (@Cash.Proof.aj ℝ _ q97 _)) (@Cash.Proof.aj ℝ _ _ _))
                      have q104 := And.left (And.right (@Cash.Rules.abs_rule ℝ q11 q3))
                      let q105 := Cash.Proof.pre q3 1 Cash.Proof.eps
                      have q106 := @Cash.Proof.cLeaf ℝ q11 q105 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q107 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 q3) q106
                      have q108 := @Cash.Proof.ajs ℝ q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q10 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q105)
                      have q109 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q10) q107 q108
                      have q110 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q109 q104
                      have q111 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q11 q105)
                      have q112 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q111 rfl
                      have q113 := Cash.Proof.preL q10 _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q22)
                      have q114 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q113 rfl
                      let q115 := Cash.Proof.pre q2 1 q105
                      let q116 := Cash.Proof.leaf ⟨0, 1, 0⟩ q115
                      let q117 := Cash.Proof.pre q10 1 q22
                      let q118 := Cash.Proof.leaf ⟨1, 0, 0⟩ q117
                      have q119 := Cash.Proof.mulL _ _ _ _ _ _ q112 q114 (@Cash.Proof.aj ℝ q11 q116 q118)
                      have q120 := @Cash.Proof.cLeaf ℝ q11 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q121 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 t) q120
                      have q122 := @Cash.Proof.cLeaf ℝ q11 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q123 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 q2) q122
                      let q124 := Cash.Proof.leaf ⟨0, 1, 0⟩ q22
                      have q125 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q124
                      have q126 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q11) q123 q125
                      have q127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q11 q14) rfl
                      have q128 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q18 rfl
                      have q129 := Cash.Proof.mulL _ _ _ _ _ _ q127 q128 (@Cash.Proof.ajs ℝ _ _ _)
                      have q130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q105) rfl
                      have q131 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q111 rfl
                      let q132 := Cash.Proof.leaf ⟨1, 0, 0⟩ q105
                      have q133 := Cash.Proof.mulR _ _ _ _ _ _ q130 q131 (@Cash.Proof.ajs ℝ q11 q132 q116)
                      have q134 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q3) q126 q133
                      let q135 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
                      let q136 := Cash.Proof.leaf ⟨1, 0, 0⟩ q45
                      let q137 := Cash.Proof.node q116 q136
                      have q138 := @Cash.Proof.aj ℝ q11 q137 (Cash.Proof.node q132 q135)
                      have q139 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q11 q136 q116) (@Cash.Proof.ajs ℝ q11 q135 q132) q138
                      have q140 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q126 q121 q129) q134 q139
                      have q141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q70 rfl
                      have q142 := @Cash.Proof.normMul ℝ _ q5 q6 q32 q63 q95 q31 (@Cash.Proof.normAtom ℝ q11 q6) q141
                      let q143 := Cash.Proof.node q132 q95
                      have q144 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q11 q132 q95) (@Cash.Proof.aj ℝ q11 q143 q135)
                      have q145 := @Cash.Proof.aj ℝ q11 q137 (Cash.Proof.node q143 q135)
                      have q146 := Cash.Proof.normAdd _ _ _ _ _ q140 q142 (Cash.Proof.left1 _ _ _ _ _ q144 q145)
                      have q147 := Cash.Proof.normAdd _ _ _ _ _ q146 (@Cash.Proof.normAtom ℝ q11 q7) (@Cash.Proof.left0 ℝ _ q137 _ _ _ _ (@Cash.Proof.left0 ℝ _ q116 q136 _ _ _ (@Cash.Proof.ajs ℝ _ q116 _) (@Cash.Proof.aj ℝ _ _ q136))
                        (@Cash.Proof.aj ℝ _ _ _))
                      have q148 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q72 rfl
                      let q149 := Cash.Proof.leaf ⟨1, 0, 1⟩ q76
                      have q150 := @Cash.Proof.normMul ℝ _ q5 q8 q32 (Cash.Proof.leaf ⟨1, 0, 0⟩ q59) q149 q31 (@Cash.Proof.normAtom ℝ q11 q8) q148
                      have q151 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q3) q150 (@Cash.Proof.ajs ℝ q11 q132 q149)
                      have q152 := @Cash.Proof.cLeaf ℝ q11 q76 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                      have q153 := @Cash.Proof.both ℝ _ q149 q132 q94 (Cash.Proof.leaf ⟨0, 1, 0⟩ q105) Cash.Proof.z Cash.Proof.z Cash.Proof.z q152 q106 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
                      have q154 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q94 _ q132 _ q94 q106 (@Cash.Proof.azr ℝ _ q94)) (@Cash.Proof.aj ℝ q11 q94 q95)
                      have q155 := Cash.Proof.left0 _ _ _ _ _ q154 (@Cash.Proof.aj ℝ q11 q98 q135)
                      let q156 := Cash.Proof.pre q7 1 Cash.Proof.eps
                      let q157 := Cash.Proof.leaf ⟨1, 0, 0⟩ q156
                      have q158 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node (Cash.Proof.node q157 q116) q136) (Cash.Proof.node q98 q135)
                      have q159 := Cash.Proof.normAdd _ _ _ _ _ q147 (Cash.Proof.normNeg _ _ _ q151 q153) (Cash.Proof.left1 _ _ _ _ _ q155 q158)
                      have q160 := @Cash.Proof.cLeaf ℝ q11 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q161 := @Cash.Proof.cLeaf ℝ q11 q156 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q162 := @Cash.Proof.cLeaf ℝ q11 q115 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q163 := Cash.Proof.leaf ⟨0, 1, 0⟩ q156
                      let q164 := Cash.Proof.leaf ⟨1, 0, 0⟩ q115
                      have q165 := @Cash.Proof.both ℝ _ q157 q116 q163 q164 Cash.Proof.z Cash.Proof.z Cash.Proof.z q161 q162 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
                      have q166 := Cash.Proof.both _ _ _ _ _ _ _ q165 q160 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
                      have q167 := @Cash.Proof.cLeaf ℝ q11 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q168 := @Cash.Proof.cLeaf ℝ q11 q76 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                      have q169 := @Cash.Proof.cLeaf ℝ q11 q74 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                      let q170 := Cash.Proof.leaf ⟨0, 1, 1⟩ q74
                      have q171 := @Cash.Proof.both ℝ _ q94 q95 q149 q170 Cash.Proof.z Cash.Proof.z Cash.Proof.z q168 q169 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
                      have q172 := Cash.Proof.both _ _ _ _ _ _ _ q171 q167 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
                      have q173 := Cash.Proof.both _ _ _ _ _ _ _ q166 q172 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
                      have q174 := @Cash.Proof.right0 ℝ _ q163 q164 q157 Cash.Proof.z q164 q161 (@Cash.Proof.azl ℝ q11 q164)
                      let q175 := Cash.Proof.leaf ⟨0, 1, 0⟩ q45
                      have q176 := Cash.Proof.right0 _ _ _ _ _ q174 (@Cash.Proof.aj ℝ q11 q164 q175)
                      let q177 := Cash.Proof.node q149 q170
                      have q178 := Cash.Proof.right1 _ _ _ _ _ q167 (@Cash.Proof.azr ℝ q11 q177)
                      have q179 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q164 q175) q177
                      have q180 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q7) q121 (@Cash.Proof.aj ℝ q11 q157 q135)
                      have q181 := Cash.Proof.normSub _ _ _ _ _ q180 (Cash.Proof.normNeg _ _ _ q159 q173) (Cash.Proof.both _ _ _ _ _ _ _ q176 q178 q179)
                      have q182 := @Cash.Proof.epsL ℝ q11 (Cash.Proof.pre A 1 Cash.Proof.eps)
                      have q183 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (Cash.Proof.preL (d K) _ _ _ 1 q182) rfl
                      have q184 := Cash.Proof.normMul _ _ _ _ _ q31 (@Cash.Proof.normAtom ℝ q11 A) q183
                      have q185 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ q10 _ _ _ (@Cash.Proof.normOne ℝ q11) (@Cash.Proof.normAtom ℝ q11 q10) (@Cash.Proof.aj ℝ _ _ _)) q184 (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                        (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                      have q186 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q11 q22) rfl
                      have q187 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (Cash.Proof.preL (d K) _ _ _ 1 q37) rfl
                      let q188 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
                      have q189 := Cash.Proof.mulL _ _ _ _ _ _ q186 q187 (@Cash.Proof.ajs ℝ q11 q188 q97)
                      let q190 := Cash.Proof.node q97 q188
                      have q191 := Cash.Proof.mulL _ _ _ _ _ _ q189 q114 (@Cash.Proof.ajs ℝ q11 q190 q118)
                      have q192 := Cash.Proof.normMul _ _ _ _ _ q185 (@Cash.Proof.normAtom ℝ q11 q2) q191
                      have q193 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q11 q82) rfl
                      have q194 := @Cash.Proof.mulL ℝ _ q97 q188 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q97 q188 q190 q193 q23 (@Cash.Proof.aj ℝ q11 q97 q188)
                      have q195 := Cash.Proof.preL (d K) _ _ _ 1 (Cash.Proof.preL A _ _ _ 1 q18)
                      have q196 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q195 (@Eq.refl Bool true)
                      let q197 := Cash.Proof.node q100 q136
                      have q198 := @Cash.Proof.mulL ℝ _ q97 q188 q15 q100 q136 q197 q196 q19 (@Cash.Proof.aj ℝ q11 q100 q136)
                      have q199 := Cash.Proof.mulR _ _ _ _ _ _ q194 q198 (@Cash.Proof.ajs ℝ q11 q190 q197)
                      have q200 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q117) (@Eq.refl Bool true)
                      have q201 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q10 _ _ _ 1 q18) rfl
                      let q202 := Cash.Proof.pre q10 1 q45
                      let q203 := Cash.Proof.leaf ⟨1, 0, 0⟩ q202
                      have q204 := Cash.Proof.mulR _ _ _ _ _ _ q200 q201 (@Cash.Proof.aj ℝ q11 q118 q203)
                      let q205 := Cash.Proof.node q136 q118
                      have q206 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q11 q118 q136) (@Cash.Proof.aj ℝ q11 q100 q205)
                      let q207 := Cash.Proof.node q97 q203
                      have q208 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q11 q203 q97) (@Cash.Proof.aj ℝ q11 q207 q188)
                      have q209 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q100 q205) (Cash.Proof.node q207 q188)
                      have q210 := Cash.Proof.mulL _ _ _ _ _ _ q204 q199 (Cash.Proof.both _ _ _ _ _ _ _ q206 q208 q209)
                      have q211 := @Cash.Proof.cLeaf ℝ q11 q87 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                      have q212 := @Cash.Proof.cLeaf ℝ q11 q117 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let q213 := Cash.Proof.leaf ⟨0, 1, 0⟩ q117
                      have q214 := @Cash.Proof.both ℝ _ q136 q118 q175 q213 Cash.Proof.z Cash.Proof.z Cash.Proof.z q160 q212 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
                      have q215 := Cash.Proof.both _ _ _ _ _ _ _ q211 q214 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
                      have q216 := @Cash.Proof.cLeaf ℝ q11 q82 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                      have q217 := @Cash.Proof.cLeaf ℝ q11 q202 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let q218 := Cash.Proof.leaf ⟨0, 1, 1⟩ q82
                      let q219 := Cash.Proof.leaf ⟨0, 1, 0⟩ q202
                      have q220 := @Cash.Proof.both ℝ _ q97 q203 q218 q219 Cash.Proof.z Cash.Proof.z Cash.Proof.z q216 q217 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
                      have q221 := Cash.Proof.both _ _ _ _ _ _ _ q220 q122 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
                      have q222 := Cash.Proof.both _ _ _ _ _ _ _ q215 q221 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
                      have q223 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normMul _ _ _ _ _ q192 q40 q210) q222
                      have q224 := @Cash.Proof.aLeaf ℝ q11 q45 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                      let q225 := Cash.Proof.leaf ⟨0, 2, 0⟩ q45
                      have q226 := Cash.Proof.right0 _ _ _ _ _ q224 (@Cash.Proof.aj ℝ q11 q225 q213)
                      let q227 := Cash.Proof.node q225 q213
                      have q228 := Cash.Proof.left1 _ _ _ _ _ q226 (@Cash.Proof.aj ℝ q11 q164 q227)
                      let q229 := Cash.Proof.leaf ⟨0, 1, 1⟩ q87
                      let q230 := Cash.Proof.node q164 q227
                      have q231 := Cash.Proof.right1 _ _ _ _ _ q228 (@Cash.Proof.aj ℝ q11 q229 q230)
                      let q232 := Cash.Proof.node q218 q219
                      let q233 := Cash.Proof.node q177 q124
                      have q234 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q11 q177 q124) (@Cash.Proof.aj ℝ q11 q232 q233)
                      let q235 := Cash.Proof.node q229 q230
                      have q236 := @Cash.Proof.aj ℝ q11 q235 (Cash.Proof.node q232 q233)
                      have q237 := Cash.Proof.normSub q9 _ _ _ _ q181 q223 (Cash.Proof.both _ _ _ _ _ _ _ q231 q234 q236)
                      have q239 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q10 _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q10) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q11)
                        (@Cash.Proof.azl ℝ q11 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (@Cash.Rules.abs_rule ℝ q11 q3))
                      have q240 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q239 q12 q114) q17 q201
                      have q241 := @Cash.Proof.cLeaf ℝ q11 q202 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q242 := @Cash.Proof.left1 ℝ _ q218 q219 q203 Cash.Proof.z q218 q241 (@Cash.Proof.azr ℝ q11 q218)
                      let q243 := Cash.Proof.node q218 q233
                      have q244 := @Cash.Proof.left0 ℝ _ q232 q233 q203 q218 q243 q242 (@Cash.Proof.aj ℝ q11 q218 q233)
                      have q245 := Cash.Proof.left1 _ _ _ _ _ q244 (@Cash.Proof.aj ℝ q11 q235 q243)
                      have q247 := @Cash.Proof.right1 ℝ _ q225 q213 q118 Cash.Proof.z q225 q212 (@Cash.Proof.azr ℝ q11 q225)
                      have q248 := @Cash.Proof.both ℝ _ q116 q118 q164 q227 Cash.Proof.z q225 q225 q162 q247 (@Cash.Proof.azl ℝ q11 q225)
                      let q249 := Cash.Proof.node q229 q225
                      have q250 := @Cash.Proof.right1 ℝ _ q229 q230 (Cash.Proof.node q116 q118) q225 q249 q248 (@Cash.Proof.aj ℝ q11 q229 q225)
                      have q251 := @Cash.Proof.right0 ℝ _ q235 q243 (Cash.Proof.node q116 q118) q249 (Cash.Proof.node q249 q243) q250 (@Cash.Proof.aj ℝ q11 q249 q243)
                      have q253 := @Cash.Proof.aLeaf ℝ q11 q45 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q254 := Cash.Proof.both _ _ _ _ _ _ _ q211 q253 (@Cash.Proof.azl ℝ q11 q175)
                      have q255 := Cash.Proof.both _ _ _ _ _ _ _ q171 q122 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
                      have q256 := Cash.Proof.both _ _ _ _ _ _ _ q216 q255 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
                      have q257 := Cash.Proof.both _ _ _ _ _ _ _ q254 q256 (@Cash.Proof.azr ℝ q11 q175)
                      have q260 := fun (q1 : ¬q9 ≤ (1 + q10 + q5 * A) * q2 * (1 + t)) => have q238 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q237 (@Cash.Proof.negLE ℝ _ q9 _ q1) :);
                        have q246 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q238 q240 q245 :); have q252 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q110 q12 q119) q246 q251 :);
                        have q258 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q103 q252 q257 :); have q259 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _
                        (Cash.Proof.hmul _ _ _ _ _ q12 q17 q19) q258 q160 :); (Cash.Proof.hfalse q259 :)
                      exact Classical.byContradiction q260))

lemma err_limit : ∃ L, Tendsto (err K) atTop (𝓝 L) := by
  obtain ⟨C,M,_,h⟩ := err_wave K
  have hv := Real.tendsto_exp_neg_atTop_nhds_zero
  have ht : Tendsto (fun t ↦ exp (-t)) atTop (𝓝[Moments.I] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hv, by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      exact ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩⟩
  have hw := (waves_cont (K := K) 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp ht
  refine ⟨_, ((Complex.continuous_re.tendsto _).comp hw |>.add_const M).congr_dist ?_⟩
  have ha := (hv.add (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)).const_mul C
  simp only [add_zero, mul_zero, pow_one] at ha
  refine squeeze_zero' (Eventually.of_forall (fun _ ↦ dist_nonneg)) ?_ ha
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [dist_comm, Real.dist_eq]
  exact (h t ht).trans (by (set_option backward.isDefEq.respectTransparency false in
                            let q2 := rexp (-t)
                            let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                            have q4 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre q2 1 Cash.Proof.eps)
                            have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q4) rfl
                            have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 C) (@Cash.Proof.normAtom ℝ q3 q2) q5
                            have q7 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre C 1 (Cash.Proof.pre q2 1 Cash.Proof.eps))
                            have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
                            have q9 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre t 1 Cash.Proof.eps)
                            have q10 := Cash.Proof.preL C _ _ _ 1 (Cash.Proof.preL q2 _ _ _ 1 q9)
                            have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                            have q12 := Cash.Proof.mulR _ _ _ _ _ _ q8 q11 (@Cash.Proof.ajs ℝ _ _ _)
                            have q13 := Cash.Proof.normMul _ _ _ _ _ q6 (@Cash.Proof.normAdd ℝ _ _ t _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normAtom ℝ _ t) (@Cash.Proof.aj ℝ _ _ _)) q12
                            have q14 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre t 1 Cash.Proof.eps)
                            have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q2 _ _ _ 1 q14) rfl
                            have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 t) (@Cash.Proof.normAtom ℝ q3 q2) q15
                            have q17 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) q16 (@Cash.Proof.ajs ℝ _ _ _)
                            have q18 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre q2 1 (Cash.Proof.pre t 1 Cash.Proof.eps))
                            have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q18) rfl
                            have q20 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 (Cash.Proof.pre q2 1 (Cash.Proof.pre t 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1
                              (Cash.Proof.pre q2 1 Cash.Proof.eps)))
                            have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 C) q17 (Cash.Proof.mulR _ _ _ _ _ _ q19 q5 q20)
                            have q22 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre C 1 (Cash.Proof.pre q2 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q23 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre C 1 (Cash.Proof.pre q2 1 (Cash.Proof.pre t 1 Cash.Proof.eps))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q24 := Cash.Proof.both _ _ _ _ _ _ _ q23 q22 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                            have q25 := Cash.Proof.normSub _ _ _ _ _ q13 (Cash.Proof.normNeg _ _ _ q21 q24) q24
                            have q28 := fun (q1 : ¬C * q2 * (1 + t) ≤ C * (q2 + t * q2)) => have q26 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q27 := (Cash.Proof.hadd _ _ _ _ _ q26
                              (@Cash.Proof.hz ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z) :); (Cash.Proof.hfalse q27 :)
                            exact Classical.byContradiction q28))

lemma psi_limit : Tendsto (fun t ↦ exp (-t)*psi K t) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let h := min (ε/5) (1/2)
  have hp : 0 < h := by (set_option backward.isDefEq.respectTransparency false in
                         let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                         have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
                         let q5 := ε / 5
                         have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         let q7 := min q5 (1 / 2)
                         have q8 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                         have q9 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 5) q8
                         let q10 := Cash.Proof.pre ε 1 Cash.Proof.eps
                         have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) (@Cash.Proof.epsR ℝ q3 q10) rfl
                         have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ε) q9 q11
                         let q13 := min q5 (1 / 2)
                         let q14 := Cash.Proof.pre q13 1 Cash.Proof.eps
                         have q15 := @Cash.Proof.cLeaf ℝ q3 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q13) q15
                         let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
                         have q18 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 4⟩ q10) q17
                         have q19 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 ε 5) q12) q16 q18
                         have q21 := fun (q2 : q7 = q5) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q19 q2
                         have q23 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                         have q24 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q23
                         have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                         have q26 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q24 q25
                         have q27 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q17
                         have q28 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 1 2) q26) q16 q27
                         have q30 := fun (q22 : q7 = 1 / 2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q28 q22
                         have q31 := And.right (And.right (@Cash.Rules.min_rule ℝ q3 q5 (1 / 2)))
                         have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q16 (@Cash.Proof.azl ℝ q3 q17)
                         have q35 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                         have q36 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
                         have q37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ε) q35 q36
                         have q38 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q37 hε
                         have q39 := Cash.Proof.hmul _ _ _ _ _ q38 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 4⟩) rfl) q11
                         have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 4⟩) (⟨0, 1, 0⟩) (⟨0, 1, 4⟩) (@Cash.Proof.epsR ℝ q3 q10) rfl
                         have q41 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q14) (@Eq.refl Bool true)
                         let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                         have q43 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 4⟩ q10) q42
                         have q45 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) rfl
                         have q46 := Cash.Proof.right0 _ _ _ _ _ q45 (@Cash.Proof.azl ℝ q3 q42)
                         have q48 := @Cash.Proof.cLeaf ℝ q3 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q52 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q25
                         have q53 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                         have q54 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q42 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) Cash.Proof.z q42 q53 (@Cash.Proof.azl ℝ q3 q42)
                         have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                         have q56 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q42
                         have q61 := fun (q1 : ¬0 < h) => have q34 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q33 (Cash.Proof.negLT _ _ _ q1) :); have q50 := (fun (q32 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node
                           (Cash.Proof.leaf ⟨1, 0, 4⟩ q10) q17)) => have q44 := (Cash.Proof.heqMul _ _ _ q32 (Cash.Proof.mulL _ _ _ _ _ _ q40 q41 q43) :); have q47 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q39 q44 q46 :);
                           have q49 := (@Cash.Proof.hadd ℝ _ Cash.Proof.Kind.ge Cash.Proof.Kind.gt q17 q42 Cash.Proof.z q34 q47 q48 :); (Cash.Proof.hfalse q49 :) :); have q60 := (fun (q51 : Cash.Proof.Holds Cash.Proof.Kind.eq
                           (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q17)) => have q57 := (Cash.Proof.heqMul _ _ _ q51 (Cash.Proof.mulL _ _ _ _ _ _ q55 q41 q56) :);
                           have q58 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q52 q57 q54 :); have q59 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q34 q58 q48 :); (Cash.Proof.hfalse q59 :) :);
                           (Or.elim (Or.imp q21 q30 q31) q50 q60 :)
                         exact Classical.byContradiction q61)
  obtain ⟨L,hL⟩ := err_limit K
  have hs (u : ℝ) : ∀ᶠ t in atTop, |err K (t+u)-err K t| ≤ h^2 := by
    have ht := (hL.comp (tendsto_atTop_add_const_right _ u tendsto_id)).sub hL
    rw [sub_self] at ht
    filter_upwards [Metric.tendsto_nhds.mp ht (h^2) (by positivity)] with t ht
    exact le_of_lt (by simpa [Real.dist_eq] using ht)
  filter_upwards [hs h, hs (-h)] with t hr hl
  rw [Real.dist_eq]
  apply lt_of_mul_lt_mul_right _ hp.le
  exact (quotient K hp (min_le_right ..) hr hl).trans_lt (by (set_option backward.isDefEq.respectTransparency false in
                                                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                              let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                              have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
                                                              let q5 := min (ε / 5) (1 / 2)
                                                              have q6 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q3 q5)
                                                              have q7 := Cash.Proof.preB q5 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                              have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 (@Eq.refl Bool true)
                                                              let q9 := Cash.Proof.pre q5 2 Cash.Proof.eps
                                                              have q10 := @Cash.Proof.aLeaf ℝ q3 q9 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                              have q11 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q6 q8) (Cash.Proof.powDouble _ _ _ _ q6 q8) q10
                                                              have q12 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q9) (@Eq.refl Bool true)
                                                              have q13 := @Cash.Proof.normMul ℝ _ 2 (h ^ 2 + h ^ 2) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q9) (Cash.Proof.leaf ⟨4, 0, 0⟩ q9)
                                                                (@Cash.Proof.normNat ℝ q3 2) q11 q12
                                                              let q14 := Cash.Proof.pre q5 1 Cash.Proof.eps
                                                              have q15 := Cash.Proof.preL ε _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q14)
                                                              have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 (@Eq.refl Bool true)
                                                              have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ε) (@Cash.Proof.normAtom ℝ q3 q5) q16
                                                              let q18 := Cash.Proof.pre ε 1 q14
                                                              have q19 := @Cash.Proof.cLeaf ℝ q3 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q20 := Cash.Proof.normSub _ _ _ _ _ q13 (Cash.Proof.normNeg _ _ _ q17 q19) (@Cash.Proof.aj ℝ _ _ _)
                                                              have q22 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q5) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) hp
                                                              have q23 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                              have q24 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 5) q23
                                                              have q25 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre ε 1 Cash.Proof.eps)
                                                              have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) q25 rfl
                                                              have q27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ε) q24 q26
                                                              have q28 := @Cash.Proof.cLeaf ℝ q3 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q29 := @Cash.Proof.normNeg ℝ _ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q14) (Cash.Proof.leaf ⟨0, 1, 0⟩ q14) (@Cash.Proof.normAtom ℝ q3 q5) q28
                                                              have q30 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 4⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
                                                              have q31 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 ε 5) q27) q29 q30
                                                              have q32 := And.left (@Cash.Rules.min_rule ℝ q3 (ε / 5) (1 / 2))
                                                              have q33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q31 q32
                                                              have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q7 rfl
                                                              have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 4⟩) (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) q15 rfl
                                                              have q36 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9) (Cash.Proof.leaf ⟨1, 0, 4⟩ q18)
                                                              have q37 := Cash.Proof.hmul _ _ _ _ _ q33 q22 (Cash.Proof.mulL _ _ _ _ _ _ q34 q35 q36)
                                                              have q38 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) (@Cash.Proof.epsR ℝ q3 q9) (@Eq.refl Bool true)
                                                              have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 4⟩) (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q18) (@Eq.refl Bool true)
                                                              let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ q18
                                                              have q41 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 5, 0⟩ q9) q40
                                                              have q42 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q37 (@Cash.Proof.hpos ℝ q3 (⟨5, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q38 q39 q41)
                                                              have q43 := @Cash.Proof.aLeaf ℝ q3 q9 (⟨1, 0, 0⟩) (⟨0, 5, 0⟩) (⟨0, 4, 0⟩) rfl
                                                              have q44 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 4, 0⟩ q9) q40
                                                              have q45 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q22 q22 q8) q42 (Cash.Proof.right0 _ _ _ _ _ q43 q44)
                                                              have q47 := fun (q1 : ¬2 * (h ^ 2 + h ^ 2) < ε * h) => have q21 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q20 (@Cash.Proof.negLT ℝ _ _ _ q1) :);
                                                                have q46 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q21 q45 (@Cash.Proof.both ℝ _ _ _ _ q40 _ _ _ (@Cash.Proof.cLeaf ℝ _ q9 _ _ (@Eq.refl Bool true))
                                                                (@Cash.Proof.cLeaf ℝ _ q18 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q46 :)
                                                              exact Classical.byContradiction q47))

set_option maxHeartbeats 4000000 in
lemma err_diff (rh : RH K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t u : ℝ), 1 ≤ t → |u| ≤ exp (-t/2) →
      |err K (t+u) - err K t| ≤ C * exp (-t) * (1+t)^2 := by
  obtain ⟨A,M,hA,h⟩ := err_wave K
  obtain ⟨B,hB,hw⟩ := waves_sub rh
  refine ⟨4*A+B, by positivity, fun t u ht hu ↦ ?_⟩
  have hu' : |u| ≤ 1 := hu.trans (exp_le_one_iff.mpr (by (set_option backward.isDefEq.respectTransparency false in
                                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                          let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                          have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q4
                                                          have q6 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                          have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 t) q5 q6
                                                          have q8 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q7 ht
                                                          have q9 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 t) q9
                                                          have q11 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                          have q12 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q11
                                                          have q13 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre t 1 Cash.Proof.eps)
                                                          have q14 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q13 rfl
                                                          have q15 := Eq.trans (@Cash.Rules.div_rule ℝ q3 (-t) 2) (Cash.Proof.normMul _ _ _ _ _ q10 q12 q14)
                                                          have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                          have q17 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
                                                          have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) q13 rfl
                                                          have q21 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
                                                          have q23 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q24 := Cash.Proof.both _ _ _ _ _ _ _ q23 q9 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                          have q26 := fun (q1 : ¬-t / 2 ≤ 0) => have q18 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q15 q16 q17) (Cash.Proof.negLE _ _ _ q1) :);
                                                            have q20 := (Cash.Proof.hmul _ _ _ _ _ q18 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q19 :); have q22 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hpos ℝ q3
                                                            (⟨1, 0, 0⟩) rfl) q20 q21 :); have q25 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q22 q24 :); (Cash.Proof.hfalse q25 :)
                                                          exact Classical.byContradiction q26)))
  (suffices q0 : rexp (-(t + u)) ≤ 3 * rexp (-t) → |err K (t + u) - err K t| ≤ (4 * A + B) * rexp (-t) * (1 + t) ^ 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @neg_add_rev ℝ AddCommGroup.toDivisionAddCommMonoid.toSubtractionMonoid t u
      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
      have q3 := @congrArg _ Prop _ _ (fun _a => rexp _a ≤ 3 * rexp (-t)) q1
      have q4 := @congrArg _ Prop _ _ (fun _a => _a ≤ 3 * rexp (-t)) (exp_add (-u) (-t))
      have q5 := @IsOrderedRing.toMulPosMono _ _ _ instIsOrderedRing
      let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
      have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
      have q9 := @Cash.Rules.div_rule ℝ q7 (Nat.cast 27182818286) (10 ^ 10)
      have q10 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q7 10)
      have q11 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
      have q12 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
      have q13 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q10 q11) q12
      have q14 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
      have q15 := Cash.Proof.powSucc _ _ _ _ _ q13 (@Cash.Proof.normNat ℝ q7 10) q14
      have q16 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
      have q17 := Cash.Proof.mLeaf _ _ _ (⟨10000000000, 0, 0⟩) (⟨1, 0, 9999999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
      have q18 := Cash.Proof.invConst _ _ _ (Cash.Proof.powDouble _ _ _ _ q15 q16) q17
      have q19 := Cash.Proof.mLeaf _ _ _ (⟨27182818286, 0, 0⟩) (⟨1, 0, 9999999999⟩) (⟨13591409143, 0, 4999999999⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
      have q20 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 27182818286) q18 q19
      have q21 := Eq.trans (@Cash.Rules.decimalNeg ℝ q7 27182818286 10) (Eq.trans q9 q20)
      have q22 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (rexp 1)) q22
      have q24 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨13591409143, 0, 4999999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps))
      have q25 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q21 q23 q24) exp_one_lt_d9
      have q26 := @Cash.Proof.hpos ℝ q7 (⟨1408590857, 0, 4999999999⟩) rfl
      have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1408590857, 0, 4999999999⟩) (⟨1408590857, 0, 4999999999⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
      have q28 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl) q26 q27
      let q30 := Cash.Proof.pre |u| 1 Cash.Proof.eps
      have q31 := @Cash.Proof.cLeaf ℝ q7 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      have q32 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (|u|)) q31
      have q33 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q30)
      have q34 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q7) q32 q33
      have q35 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q34 hu'
      have q36 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre u 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 u) q36
      have q38 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre u 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
      have q39 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q30) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre u 1 Cash.Proof.eps))
      have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (|u|)) (Cash.Proof.normNeg _ _ _ q37 q38) q39
      have q41 := And.right (And.right (@Cash.Rules.abs_rule ℝ q7 u))
      have q42 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q40 (And.left q41)
      have q43 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      have q44 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q7) q43
      have q45 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre u 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
      have q48 := @Cash.Proof.cLeaf ℝ q7 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
      have q49 := Cash.Proof.both _ _ _ _ _ _ _ q43 q48 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
      have q51 := fun (q29 : ¬-u ≤ 1) => have q46 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q37 q44 q45) (Cash.Proof.negLE _ _ _ q29) :); have q47 := (Cash.Proof.hadd _ _ _ _ _ q42 q46
        (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) q36 (@Cash.Proof.azr ℝ _ _)) :); have q50 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q35 q47 q49 :); (Cash.Proof.hfalse q50 :)
      have q52 := Iff.mpr (@exp_le_exp (-u) 1) (Classical.byContradiction q51)
      let q53 := Cash.Proof.pre (rexp (-u)) 1 Cash.Proof.eps
      have q54 := @Cash.Proof.cLeaf ℝ q7 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      have q55 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (rexp (-u))) q54
      have q56 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q53)
      have q57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (rexp 1)) q55 q56
      have q58 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q57 q52
      have q59 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q28 q58 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
      have q60 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
      have q61 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q7 3) q60
      have q62 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (rexp (-u))) q61 (@Cash.Proof.ajs ℝ _ _ _)
      have q64 := @Cash.Proof.cLeaf ℝ q7 q53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
      have q65 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨1408590857, 0, 4999999999⟩) (⟨0, 3, 0⟩) (⟨0, 13591409143, 4999999999⟩) rfl
      have q66 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 13591409143, 4999999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps))
      have q67 := @Cash.Proof.azr ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 13591409143, 4999999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps)))
      have q68 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q65 q66) q64 q67
      have q71 := fun (q6 : ¬rexp (-u) ≤ 3) => have q63 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q62 (Cash.Proof.negLE _ _ _ q6) :); have q69 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q59 q63 q68 :);
        have q70 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q25 q69 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :);
        (Cash.Proof.hfalse q70 :)
      have q72 := @mul_le_mul_of_nonneg_right _ _ _ _ _ _ _ q5 (Classical.byContradiction q71) (le_of_lt (exp_pos (-t)))
      exact q0 (Eq.mpr (id q3) (Eq.mpr (id q4) q72))); intro he)
  have h₁ := (h t (by (set_option backward.isDefEq.respectTransparency false in
                       let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                       have q3 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q3
                       have q5 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                       have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q4 q5
                       have q7 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q6 ht
                       have q8 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q8
                       have q10 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
                       have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q9 q10
                       have q13 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
                       have q15 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q16 := Cash.Proof.both _ _ _ _ _ _ _ q15 q8 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                       have q18 := fun (q1 : ¬0 ≤ t) => have q12 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 (Cash.Proof.negLE _ _ _ q1) :); have q14 := (Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q12 q13 :);
                         have q17 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q14 q16 :); (Cash.Proof.hfalse q17 :)
                       exact Classical.byContradiction q18))).trans (show _ ≤ A * exp (-t) * (1+t)^2 by
    gcongr; (set_option backward.isDefEq.respectTransparency false in
             let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
             have q3 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
             have q4 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q3
             have q5 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q5
             let q7 := Cash.Proof.pre t 1 Cash.Proof.eps
             let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
             have q9 := @Cash.Proof.ajs ℝ q2 q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
             have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q6 q9
             have q11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 ht
             have q12 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             have q13 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q8
             have q14 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q4 q11 (Cash.Proof.right0 _ _ _ _ _ q12 q13)
             have q15 := Cash.Proof.right0 _ _ _ _ _ q5 (@Cash.Proof.azl ℝ q2 q8)
             have q16 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q11 q15
             have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q7) rfl
             have q18 := Cash.Proof.preB t _ _ _ 1 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
             have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
             let q20 := Cash.Proof.pre t 2 Cash.Proof.eps
             have q21 := @Cash.Proof.ajs ℝ q2 q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q20)
             have q22 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q14 q16 (Cash.Proof.mulL _ _ _ _ _ _ q17 q19 q21)
             have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
             have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q7) rfl
             have q25 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q20)
             have q26 := @Cash.Proof.aLeaf ℝ q2 q7 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
             have q27 := Cash.Proof.both _ _ _ _ _ _ _ q25 q26 (@Cash.Proof.aj ℝ _ _ _)
             have q28 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q23 q17 q13) (Cash.Proof.mulR _ _ _ _ _ _ q24 q19 q21) q27
             have q29 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ _ _ (@Cash.Proof.normAdd ℝ _ _ t _ q8 _ (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.normAtom ℝ q2 t) q13)) q28
             have q30 := @Cash.Proof.cLeaf ℝ q2 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q31 := Cash.Proof.both _ _ _ _ _ _ _ q5 q30 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
             have q32 := @Cash.Proof.cLeaf ℝ q2 q7 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
             have q33 := Cash.Proof.both _ _ _ _ _ _ _ q31 q32 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
             have q34 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.normAtom ℝ q2 t) q13
             have q35 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q20)
             have q36 := @Cash.Proof.aLeaf ℝ q2 q7 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
             have q37 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q20) (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
             have q38 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q5 q35) q36 q37
             have q39 := Cash.Proof.normSub _ _ _ _ _ q34 (Cash.Proof.normNeg _ _ _ q29 q33) q38
             have q41 := @Cash.Proof.cLeaf ℝ q2 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q42 := Cash.Proof.both _ _ _ _ _ _ _ q30 q41 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
             have q44 := fun (q1 : ¬1 + t ≤ (1 + t) ^ 2) => have q40 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q39 (Cash.Proof.negLE _ _ _ q1) :); have q43 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q22 q40 q42 :);
               (Cash.Proof.hfalse q43 :)
             exact Classical.byContradiction q44))
  have ht0 : 0 ≤ t+u := by (set_option backward.isDefEq.respectTransparency false in
                            let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                            have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |u| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (|u|)) q3
                            have q5 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |u| 1 Cash.Proof.eps))
                            have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q4 q5
                            have q7 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q6 hu'
                            have q8 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre u 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q10 := Cash.Proof.both _ _ _ _ _ _ _ q8 q9 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                            have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ t u _ _ _ (@Cash.Proof.normAtom ℝ _ t) (@Cash.Proof.normAtom ℝ _ u) (@Cash.Proof.ajs ℝ _ _ _)) q10
                            have q12 := @Cash.Proof.azl ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre u 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)))
                            have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q11 q12
                            have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 u) q8
                            have q16 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre u 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q17 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |u| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre u 1 Cash.Proof.eps))
                            have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|u|)) (Cash.Proof.normNeg _ _ _ q15 q16) q17
                            have q19 := And.right (And.right (@Cash.Rules.abs_rule ℝ q2 u))
                            have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 (And.left q19)
                            have q21 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q21
                            have q23 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                            have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q22 q23
                            have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 ht
                            have q26 := Cash.Proof.hadd _ _ _ _ _ q20 q25 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                            have q28 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |u| 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q29 := Cash.Proof.both _ _ _ _ _ _ _ q21 q28 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                            have q31 := fun (q1 : ¬0 ≤ t + u) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 (Cash.Proof.negLE _ _ _ q1) :); have q27 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q14 q26
                              (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q16 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _))
                              (@Cash.Proof.aj ℝ _ _ _)) :); have q30 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q27 q29 :); (Cash.Proof.hfalse q30 :)
                            exact Classical.byContradiction q31)
  have h₂ := (h (t+u) ht0).trans (show _ ≤ A*(3*exp (-t))*(1+t)^2 by
    gcongr; (set_option backward.isDefEq.respectTransparency false in
             let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
             have q3 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
             have q4 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q3
             have q5 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q5
             let q7 := Cash.Proof.pre t 1 Cash.Proof.eps
             let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
             have q9 := @Cash.Proof.ajs ℝ q2 q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
             have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q6 q9
             have q11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 ht
             have q12 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             have q13 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q8
             have q14 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q4 q11 (Cash.Proof.right0 _ _ _ _ _ q12 q13)
             have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
             have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q7) rfl
             have q17 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q8
             have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q7) rfl
             have q19 := Cash.Proof.preB t _ _ _ 1 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
             have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
             let q21 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
             let q22 := Cash.Proof.pre t 2 Cash.Proof.eps
             let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
             have q24 := Cash.Proof.mulR _ _ _ _ _ _ q18 q20 (@Cash.Proof.ajs ℝ q2 q21 q23)
             have q25 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q23
             have q26 := @Cash.Proof.cLeaf ℝ q2 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q27 := Cash.Proof.both _ _ _ _ _ _ _ q25 q26 (@Cash.Proof.azr ℝ _ _)
             have q28 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q15 q16 q17) q24 q27
             have q29 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q14 q11 q28
             have q30 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAdd ℝ _ _ t _ q8 _ (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.normAtom ℝ q2 t) q13)
             have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
             have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q7) rfl
             have q33 := Cash.Proof.mulR _ _ _ _ _ _ q32 q20 (@Cash.Proof.ajs ℝ q2 q8 q23)
             have q34 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q23
             have q35 := @Cash.Proof.aLeaf ℝ q2 q7 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
             have q36 := Cash.Proof.both _ _ _ _ _ _ _ q34 q35 (@Cash.Proof.aj ℝ _ _ _)
             have q37 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q31 q16 q13) q33 q36
             have q38 := @Cash.Proof.cLeaf ℝ q2 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q39 := Cash.Proof.both _ _ _ _ _ _ _ q5 q38 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
             have q40 := @Cash.Proof.cLeaf ℝ q2 q7 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
             have q41 := Cash.Proof.both _ _ _ _ _ _ _ q39 q40 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
             have q42 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q30 q37) q41
             have q43 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.normAdd ℝ _ t u q8 _ _ (@Cash.Proof.normAtom ℝ q2 t) (@Cash.Proof.normAtom ℝ _ u) (@Cash.Proof.ajs ℝ _ q8 _)) (@Cash.Proof.right0 ℝ _ _ q8 _ _ _
               (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q8))
             have q44 := @Cash.Proof.aLeaf ℝ q2 q7 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
             let q45 := Cash.Proof.pre u 1 Cash.Proof.eps
             let q46 := Cash.Proof.leaf ⟨0, 1, 0⟩ q22
             have q47 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q45) q46
             have q48 := Cash.Proof.both _ _ _ _ _ _ _ q5 q47 (@Cash.Proof.azl ℝ _ _)
             have q49 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q45) q46) q21
             have q50 := Cash.Proof.normSub _ _ _ _ _ q43 q42 (Cash.Proof.both _ _ _ _ _ _ _ q48 q44 q49)
             have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q2 q7) rfl
             have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q45) rfl
             have q54 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q2 q22) rfl
             let q55 := Cash.Proof.leaf ⟨2, 0, 0⟩ q45
             have q56 := @Cash.Proof.aj ℝ q2 q55 (Cash.Proof.leaf ⟨0, 2, 0⟩ q22)
             have q57 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q55 (Cash.Proof.leaf ⟨0, 2, 0⟩ q22)) (Cash.Proof.leaf ⟨0, 2, 0⟩ q7)
             have q58 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q53 q54 q56) q52 q57
             have q60 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q14 (@Cash.Proof.hadd ℝ _ _ _ _ _ q8 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q11 (@Cash.Proof.right0 ℝ _ _ q8 _ _ q8 q5 (@Cash.Proof.azl ℝ _ q8)))
               (@Cash.Proof.mulL ℝ _ _ q8 q8 q8 q23 _ q16 q20 (@Cash.Proof.ajs ℝ q2 q8 q23))
             have q61 := @Cash.Proof.aLeaf ℝ q2 q7 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q62 := @Cash.Proof.aLeaf ℝ q2 q22 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q63 := Cash.Proof.left1 _ _ _ _ _ q62 (@Cash.Proof.aj ℝ q2 q55 q46)
             have q64 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q55 q46) q21
             have q67 := And.left (And.right (@Cash.Rules.abs_rule ℝ q2 u))
             have q68 := @Cash.Proof.cLeaf ℝ q2 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q69 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 u) q68
             let q70 := Cash.Proof.pre |u| 1 Cash.Proof.eps
             have q71 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q70) (Cash.Proof.leaf ⟨0, 1, 0⟩ q45)
             have q72 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|u|)) q69 q71
             have q73 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q72 q67
             have q74 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q2 q45) rfl
             have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q70) rfl
             have q76 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 2, 0⟩ q45) (Cash.Proof.leaf ⟨2, 0, 0⟩ q70)
             have q77 := Cash.Proof.hmul _ _ _ _ _ q73 (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q74 q75 q76)
             have q78 := @Cash.Proof.cLeaf ℝ q2 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q79 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (|u|)) q78
             have q80 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q70)
             have q81 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q79 q80
             have q82 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q81 hu'
             have q83 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q2 q70) rfl
             have q84 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ q70)
             have q85 := Cash.Proof.hmul _ _ _ _ _ q82 (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q3 q83 q84)
             have q86 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q77 q85 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.cLeaf ℝ _ q70 _ _ rfl) (@Cash.Proof.azr ℝ _ _))
             have q87 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
             have q88 := @Cash.Proof.cLeaf ℝ q2 q45 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
             have q89 := Cash.Proof.left0 _ _ _ _ _ q88 (@Cash.Proof.azl ℝ q2 q46)
             have q90 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q46
             have q92 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             have q93 := Cash.Proof.both _ _ _ _ _ _ _ q92 q38 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
             have q95 := fun (q1 : ¬1 + (t + u) ≤ (1 + t) ^ 2) => have q51 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q50 (Cash.Proof.negLE _ _ _ q1) :); have q59 := (Cash.Proof.hmul _ _ _ _ _ q51 (@Cash.Proof.hpos ℝ q2
               (⟨2, 0, 0⟩) rfl) q58 :); have q65 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q59 q60 (Cash.Proof.both _ _ _ _ _ _ _ q63 q61 q64) :); have q66 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q11 q65
               (@Cash.Proof.both ℝ _ _ q8 _ q21 _ _ _ (@Cash.Proof.aj ℝ _ _ _) q26 (@Cash.Proof.azr ℝ _ _)) :); have q91 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q66 q86 (Cash.Proof.both _ _ _ _ _ _ _ q87 q89 q90) :);
               have q94 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q29 q91 q93 :); (Cash.Proof.hfalse q94 :)
             exact Classical.byContradiction q95))
  have h₃ := (Complex.abs_re_le_norm _).trans (hw t (-u) ht (by (set_option backward.isDefEq.respectTransparency false in
                                                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                 let q3 := rexp (-t / 2)
                                                                 let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                 let q6 := Cash.Proof.pre u 1 Cash.Proof.eps
                                                                 have q7 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 u) q7
                                                                 let q9 := Cash.Proof.pre |(-u)| 1 Cash.Proof.eps
                                                                 have q10 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (|(-u)|)) q10
                                                                 let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                                                                 have q13 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6) q12
                                                                 have q15 := fun (q4 : |(-u)| = -u) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q8 q11 q13) q4
                                                                 have q17 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 have q18 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) q12
                                                                 have q19 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q8 q17) q11 q18
                                                                 have q21 := fun (q16 : |(-u)| = - -u) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q19 q16
                                                                 have q22 := And.right (And.right (@Cash.Rules.abs_rule ℝ q5 (-u)))
                                                                 have q24 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre |u| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (|u|)) q24
                                                                 have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q25 (@Cash.Proof.ajs ℝ _ _ _)
                                                                 have q27 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q26 hu
                                                                 have q28 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q28
                                                                 have q30 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
                                                                 have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (|(-u)|)) q29 q30
                                                                 have q33 := And.right (And.right (@Cash.Rules.abs_rule ℝ q5 u))
                                                                 have q34 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (|u|)) (@Cash.Proof.normNeg ℝ _ _ _ _ q8 q17)
                                                                   (@Cash.Proof.aj ℝ _ _ _)) (And.left q33)
                                                                 have q40 := And.left (And.right (@Cash.Rules.abs_rule ℝ q5 u))
                                                                 have q41 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ u _ _ _ (@Cash.Proof.normAtom ℝ q5 (|u|)) q8 (@Cash.Proof.aj ℝ _ _ _)) q40
                                                                 have q46 := fun (q1 : ¬|(-u)| ≤ q3) => have q32 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q31 (Cash.Proof.negLE _ _ _ q1) :); have q38 := (fun
                                                                   (q23 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6))) => have q35 := (Cash.Proof.hadd _ _ _ _ _ q23 q34
                                                                   (@Cash.Proof.both ℝ _ q12 _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ q12 _) q17 (@Cash.Proof.azr ℝ _ _)) :); have q36 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q32 q35
                                                                   (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ q12 _ _ _ q10 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                                   have q37 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q27 q36 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q28 (@Cash.Proof.azl ℝ _ _)) :);
                                                                   (Cash.Proof.hfalse q37 :) :); have q45 := (fun (q39 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q12 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6))) =>
                                                                   have q42 := (Cash.Proof.hadd _ _ _ _ _ q39 q41 (@Cash.Proof.both ℝ _ q12 _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ q12 _) q7 (@Cash.Proof.azr ℝ _ _)) :);
                                                                   have q43 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q32 q42 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ q12 _ _ _ q10 (@Cash.Proof.azr ℝ _ _))
                                                                   (@Cash.Proof.aj ℝ _ _ _)) :); have q44 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q27 q43 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q28
                                                                   (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q44 :) :); (Or.elim (Or.imp q15 q21 (And.right q22)) q38 q45 :)
                                                                 exact Classical.byContradiction q46)))
  rw [show -t + -u = -(t+u) by (set_option backward.isDefEq.respectTransparency false in
                                let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                have q4 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre u 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q5 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q6 := Cash.Proof.both _ _ _ _ _ _ _ q4 q5 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normNeg ℝ _ t _ _ (@Cash.Proof.normAtom ℝ _ t) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.normNeg ℝ _ u _ _
                                  (@Cash.Proof.normAtom ℝ _ u) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) q6
                                have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAdd ℝ _ t u _ _ _ (@Cash.Proof.normAtom ℝ _ t) (@Cash.Proof.normAtom ℝ _ u) (@Cash.Proof.ajs ℝ _ _ _))
                                  (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))) q7 q6
                                have q9 := fun (q2 : Cash.Proof.cmp Cash.Proof.Kind.gt (-t + -u) (-(t + u))) => Cash.Proof.certify _ _ _ _ q8 q2
                                have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAdd ℝ _ t u _ _ _ (@Cash.Proof.normAtom ℝ _ t) (@Cash.Proof.normAtom ℝ _ u) (@Cash.Proof.ajs ℝ _ _ _))
                                  (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q3 Cash.Proof.z))) q6
                                have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normNeg ℝ _ t _ _ (@Cash.Proof.normAtom ℝ _ t) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.normNeg ℝ _ u _ _
                                  (@Cash.Proof.normAtom ℝ _ u) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) q11 q6
                                have q13 := fun (q10 : Cash.Proof.cmp Cash.Proof.Kind.gt (-(t + u)) (-t + -u)) => Cash.Proof.certify _ _ _ _ q12 q10
                                have q15 := @Cash.Proof.mzl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                have q16 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q3) q15
                                have q18 := fun (q14 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q17 := (Cash.Proof.hadd _ _ _ _ _ q14 q16 (@Cash.Proof.azl ℝ q3 Cash.Proof.z) :); (Cash.Proof.hfalse q17 :)
                                have q21 := fun (q1 : ¬-t + -u = -(t + u)) => have q19 := (Or.resolve_left (Or.imp q9 q13 (Cash.Proof.neCases _ _ _ q1)) q18 :); have q20 := (Cash.Proof.hadd _ _ _ _ _ q19 (@Cash.Proof.hz ℝ q3)
                                  (@Cash.Proof.azl ℝ q3 Cash.Proof.z) :); (Cash.Proof.hfalse q20 :)
                                exact Classical.byContradiction q21), Complex.sub_re] at h₃
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _
   let q2 := err K (t + u)
   let q3 := q2 - err K t
   let q4 := |q3|
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let q6 := rexp (-t)
   let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q9 := Cash.Proof.pre (err K t) 1 Cash.Proof.eps
   have q10 := @Cash.Proof.cLeaf ℝ q8 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (err K t)) q10
   have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) q11 (@Cash.Proof.ajs ℝ _ _ _)
   let q13 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q14 := @Cash.Proof.cLeaf ℝ q8 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q4) q14
   let q16 := Cash.Proof.pre q2 1 Cash.Proof.eps
   let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
   let q18 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
   let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
   let q20 := Cash.Proof.node q17 q18
   have q21 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q17 q18) (@Cash.Proof.aj ℝ q8 q19 q20)
   have q23 := fun (q7 : |q3| = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q12 q15 q21) q7
   have q25 := @Cash.Proof.cLeaf ℝ q8 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q26 := @Cash.Proof.cLeaf ℝ q8 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q27 := Cash.Proof.both _ _ _ _ _ _ _ q25 q26 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   let q28 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
   let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
   let q30 := Cash.Proof.node q28 q18
   have q31 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q28 q18) (@Cash.Proof.aj ℝ q8 q29 q30)
   have q32 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q12 q27) q15 q31
   have q34 := fun (q24 : |q3| = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q32 q24
   have q35 := And.right (And.right (@Cash.Rules.abs_rule ℝ q8 q3))
   let q37 := (waves K q6).re
   have q38 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q37) (@Cash.Proof.normAtom ℝ q8 M) (@Cash.Proof.ajs ℝ _ _ _)
   have q39 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre M 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q40 := Cash.Proof.pre q37 1 Cash.Proof.eps
   have q41 := @Cash.Proof.cLeaf ℝ q8 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q42 := Cash.Proof.both _ _ _ _ _ _ _ q39 q41 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   let q43 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre M 1 Cash.Proof.eps)
   let q44 := Cash.Proof.leaf ⟨0, 1, 0⟩ q40
   have q45 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q29 q43) q44
   have q46 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q29 q43) q45
   have q47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (err K t)) (Cash.Proof.normNeg _ _ _ q38 q42) q46
   have q48 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre M 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q49 := Cash.Proof.both _ _ _ _ _ _ _ q10 q48 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q50 := @Cash.Proof.cLeaf ℝ q8 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q51 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre M 1 Cash.Proof.eps)
   let q52 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
   have q53 := @Cash.Proof.both ℝ _ (Cash.Proof.node q29 q43) q44 (Cash.Proof.node q19 q51) q52 Cash.Proof.z Cash.Proof.z Cash.Proof.z q49 q50 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q54 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q47 q53) (@Cash.Proof.both ℝ _ _ q52 _ q44 _ _ _ (@Cash.Proof.both ℝ _ q19 q51 q29 q43 _ _ _ q25 q39 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) q41
     (@Cash.Proof.azl ℝ q8 Cash.Proof.z))
   let q55 := err K t - (q37 + M)
   let q56 := |q55|
   let q57 := Cash.Proof.pre q56 1 Cash.Proof.eps
   let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
   let q59 := Cash.Proof.node q29 q58
   have q60 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q58 q29) (@Cash.Proof.aj ℝ q8 q59 q43)
   have q61 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q59 q43) q44
   have q62 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q56) q54 (Cash.Proof.right0 _ _ _ _ _ q60 q61)
   have q63 := @And.right (0 ≤ |q55|) (q55 ≤ |q55| ∧ -q55 ≤ |q55| ∧ (|q55| = q55 ∨ |q55| = -q55)) (@Cash.Rules.abs_rule ℝ q8 q55)
   have q64 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q62 (And.left (And.right q63))
   let q65 := Cash.Proof.pre q6 1 Cash.Proof.eps
   have q66 := Cash.Proof.preL A _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q65)
   have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q66 rfl
   have q68 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 A) (@Cash.Proof.normAtom ℝ q8 q6) q67
   let q69 := Cash.Proof.pre t 1 Cash.Proof.eps
   have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q69) rfl
   have q71 := Cash.Proof.preB t _ _ _ 1 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
   have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 rfl
   let q73 := Cash.Proof.pre t 2 Cash.Proof.eps
   have q74 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q69) (Cash.Proof.leaf ⟨1, 0, 0⟩ q73)
   have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q69) rfl
   have q77 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q69)
   have q78 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q73)
   have q79 := @Cash.Proof.aLeaf ℝ q8 q69 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q80 := Cash.Proof.both _ _ _ _ _ _ _ q78 q79 (@Cash.Proof.aj ℝ _ _ _)
   have q81 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q75 q76 q77) (Cash.Proof.mulR _ _ _ _ _ _ q70 q72 q74) q80
   have q82 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ _ _ (@Cash.Proof.normAdd ℝ _ _ t _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normAtom ℝ _ t) (@Cash.Proof.aj ℝ _ _ _))) q81
   let q83 := Cash.Proof.pre A 1 q65
   have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q83) rfl
   have q85 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q73)
   have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL A _ _ _ 1 q85) rfl
   have q87 := Cash.Proof.mulR _ _ _ _ _ _ q84 q86 (@Cash.Proof.ajs ℝ _ _ _)
   have q88 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q69)
   have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL A _ _ _ 1 q88) rfl
   let q90 := Cash.Proof.pre A 1 (Cash.Proof.pre q6 1 q73)
   let q91 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q90) (Cash.Proof.leaf ⟨1, 0, 0⟩ q83)
   let q92 := Cash.Proof.pre A 1 (Cash.Proof.pre q6 1 q69)
   let q93 := Cash.Proof.leaf ⟨2, 0, 0⟩ q92
   have q94 := Cash.Proof.mulR _ _ _ _ _ _ q87 q89 (@Cash.Proof.ajs ℝ q8 q91 q93)
   have q95 := @Cash.Proof.cLeaf ℝ q8 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q96 := Cash.Proof.leaf ⟨0, 1, 0⟩ q57
   have q97 := @Cash.Proof.normNeg ℝ _ q56 q58 q96 (@Cash.Proof.normAtom ℝ q8 q56) q95
   have q98 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q96 q93) q91
   have q99 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q93 q96) q98
   have q100 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q68 q82 q94) q97 q99
   have q101 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q100 h₁
   let q102 := (waves K (rexp (-(t + u)))).re
   let q103 := q102 - q37
   let q104 := |q103|
   have q105 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q37) q41
   have q106 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q102) q105 (@Cash.Proof.ajs ℝ _ _ q44)
   let q107 := Cash.Proof.pre q102 1 Cash.Proof.eps
   have q108 := @Cash.Proof.cLeaf ℝ q8 q107 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q109 := Cash.Proof.both _ _ _ _ _ _ _ q50 q108 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   let q110 := Cash.Proof.pre q104 1 Cash.Proof.eps
   let q111 := Cash.Proof.leaf ⟨1, 0, 0⟩ q110
   let q112 := Cash.Proof.leaf ⟨0, 1, 0⟩ q107
   have q113 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q52 q111) q112
   have q114 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q111 q52) q113
   have q115 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q104) (Cash.Proof.normNeg _ _ _ q106 q109) q114
   have q116 := @And.right (0 ≤ |q103|) (q103 ≤ |q103| ∧ -q103 ≤ |q103| ∧ (|q103| = q103 ∨ |q103| = -q103)) (@Cash.Rules.abs_rule ℝ q8 q103)
   have q117 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q115 (And.left q116)
   have q118 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre A 1 Cash.Proof.eps)
   have q119 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q118 rfl
   have q120 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 4) (@Cash.Proof.normAtom ℝ q8 A) q119
   have q121 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre A 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps))
   have q122 := Cash.Proof.normAdd _ _ _ _ _ q120 (@Cash.Proof.normAtom ℝ q8 B) q121
   have q123 := Cash.Proof.preL B _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q65)
   have q124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q123 rfl
   have q125 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q66 rfl
   have q126 := Cash.Proof.mulL _ _ _ _ _ _ q124 q125 (@Cash.Proof.aj ℝ _ _ _)
   have q127 := Cash.Proof.normMul _ _ _ _ _ q122 (@Cash.Proof.normAtom ℝ q8 q6) q126
   let q128 := Cash.Proof.pre B 1 q65
   have q129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q128) rfl
   have q130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL B _ _ _ 1 q85) rfl
   let q131 := Cash.Proof.leaf ⟨1, 0, 0⟩ q128
   let q132 := Cash.Proof.pre B 1 (Cash.Proof.pre q6 1 q73)
   let q133 := Cash.Proof.leaf ⟨1, 0, 0⟩ q132
   have q134 := Cash.Proof.mulR _ _ _ _ _ _ q129 q130 (@Cash.Proof.ajs ℝ q8 q131 q133)
   have q135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL B _ _ _ 1 q88) rfl
   let q136 := Cash.Proof.node q133 q131
   let q137 := Cash.Proof.pre B 1 (Cash.Proof.pre q6 1 q69)
   let q138 := Cash.Proof.leaf ⟨2, 0, 0⟩ q137
   have q139 := Cash.Proof.mulR _ _ _ _ _ _ q134 q135 (@Cash.Proof.aj ℝ q8 q136 q138)
   have q140 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (Cash.Proof.preL A _ _ _ 1 q88) rfl
   have q141 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q83) rfl
   have q142 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (Cash.Proof.preL A _ _ _ 1 q85) rfl
   let q143 := Cash.Proof.leaf ⟨4, 0, 0⟩ q83
   let q144 := Cash.Proof.leaf ⟨4, 0, 0⟩ q90
   have q145 := Cash.Proof.mulR _ _ _ _ _ _ q141 q142 (@Cash.Proof.ajs ℝ q8 q143 q144)
   let q146 := Cash.Proof.leaf ⟨8, 0, 0⟩ q92
   have q147 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.node q144 q143) q146
   let q148 := Cash.Proof.node q131 q146
   have q149 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q131 q146) (@Cash.Proof.aj ℝ q8 q133 q148)
   let q150 := Cash.Proof.node q144 q138
   have q151 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q138 q144) (@Cash.Proof.aj ℝ q8 q150 q143)
   have q152 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q133 q148) (Cash.Proof.node q150 q143)
   have q153 := Cash.Proof.mulL _ _ _ _ _ _ q139 (Cash.Proof.mulR _ _ _ _ _ _ q145 q140 q147) (Cash.Proof.both _ _ _ _ _ _ _ q149 q151 q152)
   have q154 := @Cash.Proof.cLeaf ℝ q8 q132 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q155 := @Cash.Proof.cLeaf ℝ q8 q128 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q156 := @Cash.Proof.cLeaf ℝ q8 q92 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   let q157 := Cash.Proof.leaf ⟨0, 8, 0⟩ q92
   have q158 := @Cash.Proof.both ℝ _ q131 q146 (Cash.Proof.leaf ⟨0, 1, 0⟩ q128) q157 Cash.Proof.z Cash.Proof.z Cash.Proof.z q155 q156 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q159 := Cash.Proof.both _ _ _ _ _ _ _ q154 q158 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q160 := @Cash.Proof.cLeaf ℝ q8 q83 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q161 := @Cash.Proof.cLeaf ℝ q8 q90 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q162 := @Cash.Proof.cLeaf ℝ q8 q137 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   let q163 := Cash.Proof.leaf ⟨0, 4, 0⟩ q90
   let q164 := Cash.Proof.leaf ⟨0, 2, 0⟩ q137
   have q165 := @Cash.Proof.both ℝ _ q144 q138 q163 q164 Cash.Proof.z Cash.Proof.z Cash.Proof.z q161 q162 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q166 := Cash.Proof.both _ _ _ _ _ _ _ q165 q160 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q167 := Cash.Proof.both _ _ _ _ _ _ _ q159 q166 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q168 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normMul _ _ _ _ _ q127 q82 q153) q167
   have q169 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q4) q168 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   let q171 := Cash.Proof.node q52 q163
   have q172 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q52 q163) (@Cash.Proof.aj ℝ q8 q171 q164)
   let q173 := Cash.Proof.node q171 q164
   have q174 := Cash.Proof.left0 _ _ _ _ _ q172 (@Cash.Proof.aj ℝ q8 q173 q111)
   let q175 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
   let q176 := Cash.Proof.leaf ⟨0, 4, 0⟩ q83
   let q177 := Cash.Proof.node q175 q112
   have q178 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q112 q175) (@Cash.Proof.aj ℝ q8 q176 q177)
   let q179 := Cash.Proof.node q173 q111
   let q180 := Cash.Proof.node q176 q177
   have q181 := Cash.Proof.both _ _ _ _ _ _ _ q174 q178 (@Cash.Proof.aj ℝ q8 q179 q180)
   let q182 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q132) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q128) q157)
   have q183 := @Cash.Proof.aj ℝ q8 q182 (Cash.Proof.node q179 q180)
   have q185 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normMul ℝ _ B q6 _ _ q131 (@Cash.Proof.normAtom ℝ q8 B) (@Cash.Proof.normAtom ℝ q8 q6) q124) q82 q139
   have q186 := @Cash.Proof.cLeaf ℝ q8 q110 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q187 := Cash.Proof.leaf ⟨0, 1, 0⟩ q110
   have q188 := @Cash.Proof.normNeg ℝ _ q104 q111 q187 (@Cash.Proof.normAtom ℝ q8 q104) q186
   have q189 := @Cash.Proof.aj ℝ q8 q136 (Cash.Proof.node q138 q187)
   have q190 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q138 q187) q189
   have q191 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q185 q188 q190) h₃
   let q192 := Cash.Proof.node q19 q131
   have q193 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q131 q19) (@Cash.Proof.aj ℝ q8 q133 q192)
   let q194 := Cash.Proof.node q187 q17
   have q195 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q187 q17) (@Cash.Proof.aj ℝ q8 q138 q194)
   let q196 := Cash.Proof.node q138 q194
   have q197 := Cash.Proof.right0 _ _ _ _ _ q195 (@Cash.Proof.aj ℝ q8 q196 q18)
   have q198 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q133 q192) (Cash.Proof.node q196 q18)
   have q200 := @Cash.Proof.cLeaf ℝ q8 q132 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q201 := @Cash.Proof.cLeaf ℝ q8 q128 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q202 := Cash.Proof.right1 _ _ _ _ _ q201 (@Cash.Proof.azr ℝ q8 q19)
   have q203 := Cash.Proof.left0 _ _ _ _ _ q202 (@Cash.Proof.aj ℝ q8 q19 q157)
   have q204 := Cash.Proof.both _ _ _ _ _ _ _ q200 q203 (@Cash.Proof.azl ℝ q8 (Cash.Proof.node q19 q157))
   have q205 := @Cash.Proof.cLeaf ℝ q8 q137 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q206 := @Cash.Proof.left1 ℝ _ q171 q164 q138 Cash.Proof.z q171 q205 (@Cash.Proof.azr ℝ q8 q171)
   have q207 := @Cash.Proof.right0 ℝ _ q187 q17 q111 Cash.Proof.z q17 q186 (@Cash.Proof.azl ℝ q8 q17)
   have q208 := @Cash.Proof.both ℝ _ q173 q111 q138 q194 q171 q17 (Cash.Proof.node q171 q17) q206 q207 (@Cash.Proof.aj ℝ q8 q171 q17)
   have q209 := @Cash.Proof.left0 ℝ _ q175 q112 q18 Cash.Proof.z q112 q14 (@Cash.Proof.azl ℝ q8 q112)
   have q210 := @Cash.Proof.left1 ℝ _ q176 q177 q18 q112 (Cash.Proof.node q176 q112) q209 (@Cash.Proof.aj ℝ q8 q176 q112)
   have q211 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q171 q17) (Cash.Proof.node q176 q112)
   have q212 := Cash.Proof.both _ _ _ _ _ _ _ q204 (Cash.Proof.both _ _ _ _ _ _ _ q208 q210 q211) (@Cash.Proof.aj ℝ _ _ _)
   have q214 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) q66 rfl
   have q215 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 A) (@Cash.Proof.normMul ℝ _ _ q6 _ _ _ (@Cash.Proof.normNat ℝ _ 3) (@Cash.Proof.normAtom ℝ q8 q6) (@Cash.Proof.mLeaf ℝ _ _ q65 q65 _ _ _
     (@Cash.Proof.epsL ℝ q8 q65) rfl)) q214
   have q216 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨2, 0, 0⟩) (⟨6, 0, 0⟩) (Cash.Proof.preL A _ _ _ 1 q88) rfl
   have q217 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q83) rfl
   have q218 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (Cash.Proof.preL A _ _ _ 1 q85) rfl
   let q219 := Cash.Proof.leaf ⟨3, 0, 0⟩ q83
   let q220 := Cash.Proof.leaf ⟨3, 0, 0⟩ q90
   have q221 := Cash.Proof.mulR _ _ _ _ _ _ q217 q218 (@Cash.Proof.ajs ℝ q8 q219 q220)
   let q222 := Cash.Proof.leaf ⟨6, 0, 0⟩ q92
   have q223 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.node q220 q219) q222
   have q224 := Cash.Proof.normMul _ _ _ _ _ q215 q82 (Cash.Proof.mulR _ _ _ _ _ _ q221 q216 q223)
   let q225 := q2 - (q102 + M)
   let q226 := |q225|
   let q227 := Cash.Proof.pre q226 1 Cash.Proof.eps
   have q228 := @Cash.Proof.cLeaf ℝ q8 q227 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q229 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q226) q228
   let q230 := Cash.Proof.leaf ⟨0, 1, 0⟩ q227
   let q231 := Cash.Proof.node q219 q230
   have q232 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q219 q230) (@Cash.Proof.aj ℝ q8 q220 q231)
   have q233 := @Cash.Proof.aj ℝ q8 q222 (Cash.Proof.node q220 q231)
   have q234 := Cash.Proof.normSub _ _ _ _ _ q224 q229 (Cash.Proof.left1 _ _ _ _ _ q232 q233)
   have q235 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q234 h₂
   have q236 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAdd ℝ _ q102 M _ q51 _ (@Cash.Proof.normAtom ℝ q8 q102) (@Cash.Proof.normAtom ℝ q8 M) (@Cash.Proof.ajs ℝ _ _ q51))
     (@Cash.Proof.both ℝ _ q51 _ q43 q112 _ _ _ q39 q108 (@Cash.Proof.azl ℝ q8 Cash.Proof.z))) (@Cash.Proof.right1 ℝ _ q43 q112 q17 _ _ (@Cash.Proof.aj ℝ _ q17 q112) (@Cash.Proof.aj ℝ _ q43 _))
   have q237 := @Cash.Proof.cLeaf ℝ q8 q107 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q238 := Cash.Proof.leaf ⟨1, 0, 0⟩ q107
   have q239 := @Cash.Proof.both ℝ _ q17 q112 q28 q238 Cash.Proof.z Cash.Proof.z Cash.Proof.z q26 q237 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q240 := Cash.Proof.both _ _ _ _ _ _ _ q48 q239 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q241 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q226) (Cash.Proof.normNeg _ _ _ q236 q240) (@Cash.Proof.right1 ℝ _ q51 _ _ _ _ (@Cash.Proof.right1 ℝ _ q28 q238 _ _ _ (@Cash.Proof.aj ℝ _ _ q238)
     (@Cash.Proof.aj ℝ _ q28 _)) (@Cash.Proof.aj ℝ _ q51 _))
   have q242 := @And.right (0 ≤ |q225|) (q225 ≤ |q225| ∧ -q225 ≤ |q225| ∧ (|q225| = q225 ∨ |q225| = -q225)) (@Cash.Rules.abs_rule ℝ q8 q225)
   have q243 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q241 (And.left q242)
   have q244 := @Cash.Proof.cLeaf ℝ q8 q227 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q245 := @Cash.Proof.left1 ℝ _ q219 q230 (Cash.Proof.leaf ⟨1, 0, 0⟩ q227) Cash.Proof.z q219 q244 (@Cash.Proof.azr ℝ q8 q219)
   have q246 := Cash.Proof.right0 _ _ _ _ _ q245 (@Cash.Proof.aj ℝ q8 q219 q238)
   let q247 := Cash.Proof.node q220 q28
   let q248 := Cash.Proof.node q219 q238
   have q249 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q220 q28) q246 (@Cash.Proof.aj ℝ q8 q247 q248)
   have q250 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q222 q51) (Cash.Proof.node q247 q248)
   have q251 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q222 q51) q249 q250
   have q252 := @Cash.Proof.aLeaf ℝ q8 q90 (⟨0, 4, 0⟩) (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q253 := Cash.Proof.leaf ⟨0, 1, 0⟩ q90
   have q254 := Cash.Proof.left1 _ _ _ _ _ q252 (@Cash.Proof.aj ℝ q8 q52 q253)
   let q255 := Cash.Proof.node q52 q253
   have q256 := Cash.Proof.both _ _ _ _ _ _ _ q254 q26 (@Cash.Proof.azr ℝ q8 q255)
   have q257 := @Cash.Proof.aLeaf ℝ q8 q83 (⟨0, 4, 0⟩) (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q258 := Cash.Proof.both _ _ _ _ _ _ _ q257 q237 (@Cash.Proof.azr ℝ _ _)
   let q259 := Cash.Proof.leaf ⟨0, 1, 0⟩ q83
   have q260 := Cash.Proof.both _ _ _ _ _ _ _ q256 q258 (@Cash.Proof.aj ℝ q8 q255 q259)
   have q261 := @Cash.Proof.aLeaf ℝ q8 q92 (⟨0, 8, 0⟩) (⟨6, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   let q262 := Cash.Proof.leaf ⟨0, 2, 0⟩ q92
   have q263 := Cash.Proof.left1 _ _ _ _ _ q261 (@Cash.Proof.aj ℝ q8 q19 q262)
   let q264 := Cash.Proof.node q19 q262
   have q265 := Cash.Proof.right0 _ _ _ _ _ q263 (@Cash.Proof.aj ℝ q8 q264 q51)
   have q266 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q264 q51) (Cash.Proof.node q255 q259)
   have q268 := @Cash.Proof.cLeaf ℝ q8 q92 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   let q269 := Cash.Proof.node q19 q96
   have q270 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q96 q19) q268 (@Cash.Proof.azr ℝ q8 q269)
   have q271 := Cash.Proof.right0 _ _ _ _ _ q270 (@Cash.Proof.aj ℝ q8 q269 q51)
   have q272 := @Cash.Proof.cLeaf ℝ q8 q83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q273 := @Cash.Proof.cLeaf ℝ q8 q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q274 := @Cash.Proof.right1 ℝ _ q52 q253 (Cash.Proof.leaf ⟨1, 0, 0⟩ q90) Cash.Proof.z q52 q273 (@Cash.Proof.azr ℝ q8 q52)
   have q275 := Cash.Proof.both _ _ _ _ _ _ _ q274 q272 (@Cash.Proof.azr ℝ q8 q52)
   have q276 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q269 q51) q52
   have q281 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q56) (Cash.Proof.normNeg _ _ _ q47 q53) (@Cash.Proof.right0 ℝ _ _ q52 q58 _ _ (@Cash.Proof.right0 ℝ _ q19 q51 q58 _ _ (@Cash.Proof.ajs ℝ _ q58 q19)
     (@Cash.Proof.aj ℝ _ _ q51)) (@Cash.Proof.aj ℝ _ _ q52))
   have q282 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q281 (And.left q63)
   have q283 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q104 _ q111 _ _ (@Cash.Proof.normAtom ℝ q8 q104) (@Cash.Proof.normNeg ℝ _ _ _ _ (Cash.Proof.normNeg _ _ _ q106 q109)
     (@Cash.Proof.both ℝ _ q52 q112 q44 q238 _ _ _ q41 q237 (@Cash.Proof.azl ℝ q8 Cash.Proof.z))) (@Cash.Proof.right0 ℝ _ q44 q238 q111 _ _ (@Cash.Proof.ajs ℝ _ q111 q44) (@Cash.Proof.aj ℝ _ _ q238))) (And.left (And.right q116))
   let q284 := Cash.Proof.node q44 q163
   have q285 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q44 q163) (@Cash.Proof.aj ℝ q8 q284 q164)
   let q286 := Cash.Proof.node q284 q164
   have q287 := Cash.Proof.left0 _ _ _ _ _ q285 (@Cash.Proof.aj ℝ q8 q286 q111)
   let q288 := Cash.Proof.node q175 q238
   have q289 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q238 q175) (@Cash.Proof.aj ℝ q8 q176 q288)
   let q290 := Cash.Proof.node q286 q111
   let q291 := Cash.Proof.node q176 q288
   have q292 := Cash.Proof.both _ _ _ _ _ _ _ q287 q289 (@Cash.Proof.aj ℝ q8 q290 q291)
   have q293 := @Cash.Proof.aj ℝ q8 q182 (Cash.Proof.node q290 q291)
   let q295 := Cash.Proof.node q29 q131
   have q296 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q131 q29) (@Cash.Proof.aj ℝ q8 q133 q295)
   let q297 := Cash.Proof.node q187 q28
   have q298 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q187 q28) (@Cash.Proof.aj ℝ q8 q138 q297)
   let q299 := Cash.Proof.node q138 q297
   have q300 := Cash.Proof.right0 _ _ _ _ _ q298 (@Cash.Proof.aj ℝ q8 q299 q18)
   have q301 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q133 q295) (Cash.Proof.node q299 q18)
   have q303 := Cash.Proof.right1 _ _ _ _ _ q201 (@Cash.Proof.azr ℝ q8 q29)
   have q304 := Cash.Proof.left0 _ _ _ _ _ q303 (@Cash.Proof.aj ℝ q8 q29 q157)
   have q305 := Cash.Proof.both _ _ _ _ _ _ _ q200 q304 (@Cash.Proof.azl ℝ q8 (Cash.Proof.node q29 q157))
   have q306 := @Cash.Proof.left1 ℝ _ q284 q164 q138 Cash.Proof.z q284 q205 (@Cash.Proof.azr ℝ q8 q284)
   have q307 := @Cash.Proof.right0 ℝ _ q187 q28 q111 Cash.Proof.z q28 q186 (@Cash.Proof.azl ℝ q8 q28)
   have q308 := @Cash.Proof.both ℝ _ q286 q111 q138 q297 q284 q28 (Cash.Proof.node q284 q28) q306 q307 (@Cash.Proof.aj ℝ q8 q284 q28)
   have q309 := @Cash.Proof.left0 ℝ _ q175 q238 q18 Cash.Proof.z q238 q14 (@Cash.Proof.azl ℝ q8 q238)
   have q310 := @Cash.Proof.left1 ℝ _ q176 q288 q18 q238 (Cash.Proof.node q176 q238) q309 (@Cash.Proof.aj ℝ q8 q176 q238)
   have q311 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q284 q28) (Cash.Proof.node q176 q238)
   have q312 := Cash.Proof.both _ _ _ _ _ _ _ q305 (Cash.Proof.both _ _ _ _ _ _ _ q308 q310 q311) (@Cash.Proof.aj ℝ _ _ _)
   have q314 := @Cash.Proof.cLeaf ℝ q8 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q315 := Cash.Proof.both _ _ _ _ _ _ _ q314 q108 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q316 := @Cash.Proof.both ℝ _ q51 (Cash.Proof.node q28 q238) q43 (Cash.Proof.node q17 q112) Cash.Proof.z Cash.Proof.z Cash.Proof.z q39 q315 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q317 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q236 q240) q316
   have q318 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q226) q317 (@Cash.Proof.right1 ℝ _ q43 _ _ _ _ (@Cash.Proof.right1 ℝ _ q17 q112 _ _ _ (@Cash.Proof.aj ℝ _ _ q112) (@Cash.Proof.aj ℝ _ q17 _))
     (@Cash.Proof.aj ℝ _ q43 _))
   have q319 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q318 (And.left (And.right q242))
   let q320 := Cash.Proof.node q219 q112
   have q321 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q227) q112 q231 q219 q320 q245 (@Cash.Proof.aj ℝ q8 q219 q112)
   let q322 := Cash.Proof.node q220 q17
   have q323 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q220 q17) q321 (@Cash.Proof.aj ℝ q8 q322 q320)
   have q324 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q222 q43) (Cash.Proof.node q322 q320)
   have q325 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q222 q43) q323 q324
   have q326 := Cash.Proof.both _ _ _ _ _ _ _ q257 q108 (@Cash.Proof.azr ℝ q8 q259)
   let q327 := Cash.Proof.node q44 q253
   have q328 := @Cash.Proof.left1 ℝ _ q44 q163 q220 q253 q327 q252 (@Cash.Proof.aj ℝ q8 q44 q253)
   have q329 := Cash.Proof.both _ _ _ _ _ _ _ q328 q314 (@Cash.Proof.azr ℝ q8 q327)
   have q330 := Cash.Proof.both _ _ _ _ _ _ _ q329 q326 (@Cash.Proof.aj ℝ q8 q327 q259)
   let q331 := Cash.Proof.node q29 q262
   have q332 := @Cash.Proof.left1 ℝ _ q29 q157 q222 q262 q331 q261 (@Cash.Proof.aj ℝ q8 q29 q262)
   have q333 := Cash.Proof.right0 _ _ _ _ _ q332 (@Cash.Proof.aj ℝ q8 q331 q43)
   have q334 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q331 q43) (Cash.Proof.node q327 q259)
   let q336 := Cash.Proof.node q29 q96
   have q337 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q96 q29) q268 (@Cash.Proof.azr ℝ q8 q336)
   have q338 := Cash.Proof.right0 _ _ _ _ _ q337 (@Cash.Proof.aj ℝ q8 q336 q43)
   have q339 := @Cash.Proof.right1 ℝ _ q44 q253 (Cash.Proof.leaf ⟨1, 0, 0⟩ q90) Cash.Proof.z q44 q273 (@Cash.Proof.azr ℝ q8 q44)
   have q340 := Cash.Proof.both _ _ _ _ _ _ _ q339 q272 (@Cash.Proof.azr ℝ q8 q44)
   have q341 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q336 q43) q44
   have q346 := fun (q1 : ¬q4 ≤ (4 * A + B) * q6 * (1 + t) ^ 2) => have q170 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q169 (@Cash.Proof.negLE ℝ _ q4 _ q1) :); have q184 := (Cash.Proof.hadd _ _ _ _ _ q117 q170
     (Cash.Proof.right1 _ _ _ _ _ q181 q183) :); have q279 := (fun (q36 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q19 q20)) => have q199 := (Cash.Proof.hadd _ _ _ _ _ q191 q36 (Cash.Proof.both _ _ _ _ _ _ _ q193 q197 q198) :);
     have q213 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q184 q199 q212 :); have q267 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q213 (Cash.Proof.hadd _ _ _ _ _ q235 q243 q251)
     (Cash.Proof.both _ _ _ _ _ _ _ q265 q260 q266) :); have q277 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q101 q267 (Cash.Proof.both _ _ _ _ _ _ _ q271 q275 q276) :); have q278 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q64 q277
     (@Cash.Proof.both ℝ _ _ q44 _ q52 _ _ _ (@Cash.Proof.both ℝ _ q59 q43 q269 q51 _ _ _ (@Cash.Proof.both ℝ _ q29 q58 q19 q96 _ _ _ q10 q95 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) q48 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) q50
     (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q278 :) :); have q294 := (Cash.Proof.hadd _ _ _ _ _ q283 q170 (Cash.Proof.right1 _ _ _ _ _ q292 q293) :); have q344 := (fun (q280 : Cash.Proof.Holds Cash.Proof.Kind.eq
     (Cash.Proof.node q29 q30)) => have q302 := (Cash.Proof.hadd _ _ _ _ _ q191 q280 (Cash.Proof.both _ _ _ _ _ _ _ q296 q300 q301) :); have q313 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q294 q302 q312 :);
     have q335 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q313 (Cash.Proof.hadd _ _ _ _ _ q235 q319 q325) (Cash.Proof.both _ _ _ _ _ _ _ q333 q330 q334) :);
     have q342 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q101 q335 (Cash.Proof.both _ _ _ _ _ _ _ q338 q340 q341) :); have q343 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q282 q342 (@Cash.Proof.both ℝ _ _ q52 _ q44 _ _ _
     (@Cash.Proof.both ℝ _ _ q51 q336 q43 _ _ _ (@Cash.Proof.both ℝ _ q19 q58 q29 q96 _ _ _ q25 q95 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) q39 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) q41 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) :);
     (Cash.Proof.hfalse q343 :) :); (Or.elim (Or.imp q23 q34 (And.right q35)) q279 q344 :)
   exact Classical.byContradiction q346)

set_option maxHeartbeats 4000000 in
lemma psi_effective (rh : RH K) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      |psi K t - exp t| ≤ C * exp (t/2) * (1+t)^2 := by
  obtain ⟨D,hD,h⟩ := err_diff K rh
  have hp := psi_nonneg K 1
  let C := 4*(D+1) + psi K 1 + exp 1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,fun t ht ↦ ?_⟩
  rcases le_total t 1 with hl | hl
  · calc
      _ ≤ C := by (set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1 _ _
                   let q2 := psi K t - rexp t
                   let q3 := |q2|
                   let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                   let q6 := Cash.Proof.pre (rexp t) 1 Cash.Proof.eps
                   have q7 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp t)) q7
                   let q9 := Cash.Proof.pre (psi K t) 1 Cash.Proof.eps
                   let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                   let q11 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                   have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (psi K t)) q8 (@Cash.Proof.ajs ℝ q5 q10 q11)
                   let q13 := Cash.Proof.pre q3 1 Cash.Proof.eps
                   have q14 := @Cash.Proof.cLeaf ℝ q5 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q14
                   let q16 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
                   let q17 := Cash.Proof.node q16 q10
                   have q18 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q10 q16) (@Cash.Proof.aj ℝ q5 q11 q17)
                   have q20 := fun (q4 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q12 q15 q18) q4
                   have q22 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q23 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                   have q25 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9) q16
                   let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                   have q27 := @Cash.Proof.aj ℝ q5 q26 (Cash.Proof.node q16 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9))
                   have q28 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q12 q24) q15 (Cash.Proof.left1 _ _ _ _ _ q25 q27)
                   have q30 := fun (q21 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q28 q21
                   have q31 := And.right (And.right (@Cash.Rules.abs_rule ℝ q5 q2))
                   have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                   have q34 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) q33
                   have q35 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q11 _ (@Cash.Proof.normAtom ℝ _ _) q8 (@Cash.Proof.aj ℝ _ _ q11)) (Iff.mpr (@exp_le_exp t 1) hl)
                   have q36 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps))
                   have q37 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps))) q11
                   have q38 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q34 q35 (Cash.Proof.right0 _ _ _ _ _ q36 q37)
                   have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                   have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp t)) q39 (@Cash.Proof.azr ℝ q5 q26)
                   have q41 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q40 (exp_pos t)
                   have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                   have q43 := Cash.Proof.hmul _ _ _ _ _ q41 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q42
                   let q44 := Cash.Proof.pre D 1 Cash.Proof.eps
                   have q45 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q44) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                   have q46 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 D) (@Cash.Proof.normOne ℝ q5) q45
                   have q47 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                   have q48 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q44) rfl
                   let q49 := Cash.Proof.leaf ⟨4, 0, 0⟩ q44
                   have q50 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) q49
                   have q51 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 4) q46 (Cash.Proof.mulR _ _ _ _ _ _ q47 q48 q50)
                   have q52 := Cash.Proof.normAdd _ _ _ _ _ q51 (@Cash.Proof.normAtom ℝ q5 (psi K 1)) (@Cash.Proof.left0 ℝ _ _ q49 _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q49))
                   have q53 := Cash.Proof.normAdd _ _ _ _ _ q52 (@Cash.Proof.normAtom ℝ q5 (rexp 1)) (@Cash.Proof.left0 ℝ _ _ q49 _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q36 (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q49))
                   have q54 := @Cash.Proof.cLeaf ℝ q5 q44 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                   let q55 := Cash.Proof.pre (psi K 1) 1 Cash.Proof.eps
                   have q56 := @Cash.Proof.cLeaf ℝ q5 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q57 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                   have q58 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q59 := Cash.Proof.both _ _ _ _ _ _ _ q57 q58 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                   have q60 := Cash.Proof.both _ _ _ _ _ _ _ q59 q56 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                   have q61 := Cash.Proof.both _ _ _ _ _ _ _ q60 q54 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                   have q62 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (Cash.Proof.normNeg _ _ _ q53 q61) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                   have q65 := @Cash.Proof.aLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                   let q66 := Cash.Proof.leaf ⟨0, 1, 0⟩ q55
                   have q67 := Cash.Proof.right0 _ _ _ _ _ q65 (@Cash.Proof.aj ℝ q5 q26 q66)
                   let q68 := Cash.Proof.node q26 q66
                   have q69 := Cash.Proof.both _ _ _ _ _ _ _ q59 q67 (@Cash.Proof.azl ℝ q5 q68)
                   have q70 := @Cash.Proof.aj ℝ q5 q68 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ q44) (Cash.Proof.leaf ⟨1, 0, 0⟩ q13))
                   have q72 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (psi K 1)) (@Cash.Proof.normNeg ℝ _ _ q10 _ (@Cash.Proof.normAtom ℝ q5 (psi K t)) q23)
                     (@Cash.Proof.aj ℝ _ _ _)) (@psi_mono K qi1 _ _ hl)
                   have q73 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q44)
                   have q74 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 D) q39 q73
                   have q75 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q74 hD
                   have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q44) rfl
                   have q77 := Cash.Proof.hmul _ _ _ _ _ q75 (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) q76
                   have q78 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q72 q77 (@Cash.Proof.left1 ℝ _ _ _ q49 _ _ (@Cash.Proof.ajs ℝ _ _ q49) (@Cash.Proof.aj ℝ _ _ _))
                   have q84 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (psi K t)) q39 (@Cash.Proof.azr ℝ q5 q10)
                   have q85 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q84 (@psi_nonneg K qi1 t)
                   have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q9) rfl
                   have q87 := Cash.Proof.hmul _ _ _ _ _ q85 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q86
                   have q88 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ q9) q49
                   have q89 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q87 q77 q88
                   have q90 := @Cash.Proof.aLeaf ℝ q5 q9 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q91 := Cash.Proof.right1 _ _ _ _ _ q90 (@Cash.Proof.aj ℝ q5 q49 q10)
                   have q92 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q55) (Cash.Proof.node q49 q10)
                   have q93 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q72 q89 (Cash.Proof.left1 _ _ _ _ _ q91 q92)
                   have q96 := fun (q1 : ¬q3 ≤ C) => have q63 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q62 (Cash.Proof.negLE _ _ _ q1) :); have q64 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q43 q63
                     (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                     have q71 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q38 q64 (Cash.Proof.right0 _ _ _ _ _ q69 q70) :); have q79 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q71 q78
                     (@Cash.Proof.both ℝ _ q68 _ _ _ q26 _ _ (@Cash.Proof.left1 ℝ _ q26 q66 _ _ q26 (@Cash.Proof.cLeaf ℝ _ q55 _ _ rfl) (@Cash.Proof.azr ℝ q5 q26)) (@Cash.Proof.both ℝ _ _ _ q49 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q44 _ _ rfl)
                     (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ q26 _)) :); have q81 := (fun (q32 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q11 q17)) =>
                     have q80 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q32 q79 (@Cash.Proof.both ℝ _ q11 q17 q26 _ _ _ _ q22 (@Cash.Proof.both ℝ _ q16 q10 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q13 _ _ rfl) q23
                     (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q80 :) :); have q82 := (Or.resolve_left (Or.imp q20 q30 (And.right q31)) q81 :);
                     have q83 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q38 q63 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ q11 _ q66 _ _ _ q59 (@Cash.Proof.aj ℝ _ q11 q66) (@Cash.Proof.azl ℝ _ _))
                     (@Cash.Proof.aj ℝ _ _ _)) :); have q94 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q83 q93 (@Cash.Proof.both ℝ _ _ _ _ _ q11 _ _ (@Cash.Proof.left1 ℝ _ q11 q66 _ _ q11
                     (@Cash.Proof.cLeaf ℝ _ q55 _ _ rfl) (@Cash.Proof.azr ℝ _ q11)) (@Cash.Proof.both ℝ _ _ _ q49 q10 _ _ _ (@Cash.Proof.cLeaf ℝ _ q44 _ _ rfl) (@Cash.Proof.aj ℝ _ _ q10) (@Cash.Proof.azl ℝ _ _))
                     (@Cash.Proof.aj ℝ _ q11 _)) :); have q95 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q82 q94 (@Cash.Proof.both ℝ _ q26 _ q11 _ _ _ _ q7 (@Cash.Proof.both ℝ _ q16 _ _ q10 _ _ _ (@Cash.Proof.cLeaf ℝ _ q13 _ _ rfl)
                     (@Cash.Proof.cLeaf ℝ _ q9 _ _ rfl) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q95 :)
                   exact Classical.byContradiction q96)
      _ ≤ _ :=
          le_trans (le_mul_of_one_le_right hC.le (one_le_exp_iff.mpr (by (set_option backward.isDefEq.respectTransparency false in
                                                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                          let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                          have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                          let q5 := Cash.Proof.pre t 1 Cash.Proof.eps
                                                                          have q6 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                                                                          have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 t) q4 q6
                                                                          have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 ht
                                                                          have q9 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                          have q10 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q9
                                                                          have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
                                                                          have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 t) q10 q11
                                                                          have q13 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                                          have q14 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 t 2) q12) q13
                                                                          have q15 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 1⟩ q5)
                                                                          have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q14 q15
                                                                          have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
                                                                          have q20 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q22 := fun (q1 : ¬0 ≤ t / 2) => have q17 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 (Cash.Proof.negLE _ _ _ q1) :);
                                                                            have q19 := (Cash.Proof.hmul _ _ _ _ _ q17 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q18 :); have q21 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q19 q20 :);
                                                                            (Cash.Proof.hfalse q21 :)
                                                                          exact Classical.byContradiction q22))))
            (le_mul_of_one_le_right (by positivity) (by (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                         have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                         let q4 := Cash.Proof.pre t 1 Cash.Proof.eps
                                                         have q5 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                                         have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q3 q5
                                                         have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 ht
                                                         have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q4) rfl
                                                         have q9 := Cash.Proof.preB t _ _ _ 1 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
                                                         have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
                                                         have q11 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 2 Cash.Proof.eps))
                                                         have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                         have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q4) rfl
                                                         have q14 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                                         have q15 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 2 Cash.Proof.eps))
                                                         have q16 := @Cash.Proof.aLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                         have q17 := Cash.Proof.both _ _ _ _ _ _ _ q15 q16 (@Cash.Proof.aj ℝ _ _ _)
                                                         have q18 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q12 q13 q14) (Cash.Proof.mulR _ _ _ _ _ _ q8 q10 q11) q17
                                                         have q19 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ _ _ (@Cash.Proof.normAdd ℝ _ _ t _ _ _ (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.normAtom ℝ q2 t)
                                                           (@Cash.Proof.aj ℝ _ _ _))) q18
                                                         have q20 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q21 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q22 := Cash.Proof.both _ _ _ _ _ _ _ q20 q21 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                         have q23 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                         have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                         have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q19 q24) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q20
                                                           (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                         have q27 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 2 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q28 := @Cash.Proof.aLeaf ℝ q2 q4 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q29 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                                         have q31 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q33 := fun (q1 : ¬1 ≤ (1 + t) ^ 2) => have q26 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 (Cash.Proof.negLE _ _ _ q1) :);
                                                           have q30 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q26 (@Cash.Proof.hmul ℝ _ _ _ _ _ _ (@Cash.Proof.hadd ℝ _ _ _ _ _ _ (@Cash.Proof.hpos ℝ _ _ rfl) q7 q14) q7
                                                           (@Cash.Proof.mulL ℝ _ _ _ _ _ _ _ q13 q10 q11)) (Cash.Proof.both _ _ _ _ _ _ _ q27 q28 q29) :); have q32 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q30 q31 :);
                                                           (Cash.Proof.hfalse q32 :)
                                                         exact Classical.byContradiction q33)))
  let u := exp (-t/2)/2
  have hx := exp_pos (-t/2)
  have hy : 0 < u := by positivity
  have hu : |u| ≤ exp (-t/2) := by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    let q3 := rexp (-t / 2)
                                    let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                    let q6 := q3 / 2
                                    let q7 := |q6|
                                    have q8 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                    have q9 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 2) q8
                                    let q10 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                    have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q10) (@Eq.refl Bool true)
                                    have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q9 q11
                                    let q13 := |q6|
                                    let q14 := Cash.Proof.pre q13 1 Cash.Proof.eps
                                    have q15 := @Cash.Proof.cLeaf ℝ q5 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q13) q15
                                    let q17 := Cash.Proof.leaf ⟨1, 0, 1⟩ q10
                                    let q18 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
                                    have q19 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 q3 2) q12) q16 (@Cash.Proof.ajs ℝ q5 q17 q18)
                                    have q21 := fun (q4 : q7 = q6) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q19 q4
                                    have q23 := @Cash.Proof.cLeaf ℝ q5 q10 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                    let q24 := Cash.Proof.leaf ⟨0, 1, 1⟩ q10
                                    have q25 := @Cash.Proof.normNeg ℝ _ q6 q17 q24 (Eq.trans (@Cash.Rules.div_rule ℝ q5 q3 2) q12) q23
                                    have q26 := Cash.Proof.normSub _ _ _ _ _ q25 q16 (@Cash.Proof.ajs ℝ q5 q24 q18)
                                    have q28 := fun (q22 : q7 = -q6) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q26 q22
                                    have q29 := And.right (And.right (@Cash.Rules.abs_rule ℝ q5 q6))
                                    have q31 := @Cash.Proof.cLeaf ℝ q5 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    let q32 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                                    have q33 := @Cash.Proof.normNeg ℝ _ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) q32 (@Cash.Proof.normAtom ℝ q5 q3) q31
                                    let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                                    have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q13) q33 (@Cash.Proof.aj ℝ q5 q34 q32)
                                    have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                    have q38 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 q3 2) q12) q37 (@Cash.Proof.azr ℝ q5 q17)
                                    have q39 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q38 hy
                                    have q40 := @Cash.Proof.aLeaf ℝ q5 q10 (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                    have q41 := @Cash.Proof.left1 ℝ _ q34 q32 q17 q24 (Cash.Proof.node q34 q24) q40 (@Cash.Proof.aj ℝ q5 q34 q24)
                                    have q42 := @Cash.Proof.cLeaf ℝ q5 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q43 := Cash.Proof.both _ _ _ _ _ _ _ q42 q23 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                    have q47 := @Cash.Proof.cLeaf ℝ q5 q10 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                    have q48 := @Cash.Proof.both ℝ _ q18 q24 q34 q17 Cash.Proof.z Cash.Proof.z Cash.Proof.z q42 q47 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                    have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨3, 0, 0⟩) (⟨3, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q10) rfl
                                    let q50 := Cash.Proof.leaf ⟨3, 0, 1⟩ q10
                                    have q51 := @Cash.Proof.hmul ℝ _ Cash.Proof.Kind.gt Cash.Proof.Kind.gt q17 (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) q50 q39 (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) q49
                                    have q52 := @Cash.Proof.aLeaf ℝ q5 q10 (⟨0, 1, 0⟩) (⟨3, 0, 1⟩) (⟨1, 0, 1⟩) rfl
                                    have q53 := @Cash.Proof.left1 ℝ _ q34 q32 q50 q17 (Cash.Proof.node q34 q17) q52 (@Cash.Proof.aj ℝ q5 q34 q17)
                                    have q56 := fun (q1 : ¬|u| ≤ q3) => have q36 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q35 (Cash.Proof.negLE _ _ _ q1) :); have q45 := (fun (q30 : Cash.Proof.Holds Cash.Proof.Kind.eq
                                      (Cash.Proof.node q18 q17)) => have q44 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q30 (Cash.Proof.hadd _ _ _ _ _ q36 q39 q41) q43 :); (Cash.Proof.hfalse q44 :) :); have q46 := (Or.resolve_left
                                      (Or.imp q21 q28 (And.right q29)) q45 :); have q54 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q36 q51 q53 :); have q55 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q46 q54 q48 :);
                                      (Cash.Proof.hfalse q55 :)
                                    exact Classical.byContradiction q56)
  (suffices q0 : u ≤ 1 / 2 → |psi K t - rexp t| ≤ C * rexp (t / 2) * (1 + t) ^ 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
      have q5 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q4) q5
      let q7 := Cash.Proof.pre t 1 Cash.Proof.eps
      have q8 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
      have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 t) q6 q8
      have q10 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ q9 hl
      have q11 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 t) q11
      have q13 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
      have q14 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 2) q13
      have q15 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
      have q16 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (-t) 2) (Cash.Proof.normMul _ _ _ _ _ q12 q14 q15)
      have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
      have q18 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨0, 1, 1⟩ q7)
      have q20 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
      have q22 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
      have q24 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
      have q25 := Cash.Proof.both _ _ _ _ _ _ _ q24 q11 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
      have q27 := fun (q3 : ¬-t / 2 ≤ 0) => have q19 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q16 q17 q18) (Cash.Proof.negLE _ _ _ q3) :); have q21 := (Cash.Proof.hmul _ _ _ _ _ q19
        (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q20 :); have q23 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) q21 q22 :); have q26 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q10 q23 q25 :);
        (Cash.Proof.hfalse q26 :)
      have q28 := Iff.mpr (@exp_le_one_iff (-t / 2)) (Classical.byContradiction q27)
      let q29 := rexp (-t / 2)
      let q30 := Cash.Proof.pre q29 1 Cash.Proof.eps
      have q31 := @Cash.Proof.cLeaf ℝ q4 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      have q32 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q29) q31
      have q33 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q30)
      have q34 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q32 q33
      have q35 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q34 q28
      have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q30) (@Eq.refl Bool true)
      have q37 := @Cash.Proof.normMul ℝ _ q29 ((2)⁻¹) (Cash.Proof.leaf ⟨1, 0, 0⟩ q30) (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q30) (@Cash.Proof.normAtom ℝ q4 q29) q14 q36
      have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
      have q39 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q14 q38
      have q40 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
      have q41 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 1 2) q39) q40
      have q42 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 q29 2) q37) q41 (@Cash.Proof.ajs ℝ _ _ _)
      have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
      have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q30) rfl
      have q46 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q30)
      have q49 := fun (q1 : ¬u ≤ 1 / 2) => have q43 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q42 (Cash.Proof.negLE _ _ _ q1) :); have q47 := (Cash.Proof.hmul _ _ _ _ _ q43 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl)
        (Cash.Proof.mulL _ _ _ _ _ _ q44 q45 q46) :); have q48 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q35 q47 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q5 (@Cash.Proof.cLeaf ℝ _ q30 _ _ (@Eq.refl Bool true))
        (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q48 :)
      exact q0 (Classical.byContradiction q49)); intro hu')
  have hq := quotient K hy hu' (h t u hl hu) (h t (-u) hl (by rwa [abs_neg]))
  have hu2 : u^2 = exp (-t)/4 := by
    rw [div_pow, pow_two (exp _), ← exp_add, add_halves]
    norm_num
  have he : exp (-t) * psi K t - 1 = exp (-t) * (psi K t - exp t) := by
    rw [mul_sub, ← exp_add]; simp
  rw [hu2, he, abs_mul, abs_of_pos (exp_pos _)] at hq
  have hq' : |psi K t - exp t| * u ≤ 2*(1/4+D*(1+t)^2) := by
    apply le_of_mul_le_mul_left _ (exp_pos (-t))
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ _
     let q2 := rexp (-t)
     let q3 := |psi K t - rexp t|
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q7 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
     have q8 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q6 4) q7
     let q9 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q6 q9) rfl
     have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q8 q10
     let q12 := Cash.Proof.pre D 1 Cash.Proof.eps
     have q13 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q12)
     have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
     have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 D) (@Cash.Proof.normAtom ℝ q6 q2) q14
     have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
     let q17 := Cash.Proof.pre t 1 Cash.Proof.eps
     have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q17) rfl
     have q19 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q17)
     have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q17) rfl
     have q21 := Cash.Proof.preB t _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
     have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
     have q23 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 2 Cash.Proof.eps))
     have q24 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 2 Cash.Proof.eps))
     have q25 := @Cash.Proof.aLeaf ℝ q6 q17 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q26 := Cash.Proof.both _ _ _ _ _ _ _ q24 q25 (@Cash.Proof.aj ℝ _ _ _)
     have q27 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q16 q18 q19) (Cash.Proof.mulR _ _ _ _ _ _ q20 q22 q23) q26
     have q28 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ _ _ (@Cash.Proof.normAdd ℝ _ _ t _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normAtom ℝ _ t) (@Cash.Proof.aj ℝ _ _ _))) q27
     let q29 := Cash.Proof.pre q2 1 q12
     have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q29) rfl
     have q31 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre t 2 Cash.Proof.eps)
     have q32 := Cash.Proof.preL q2 _ _ _ 1 (Cash.Proof.preL D _ _ _ 1 q31)
     have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
     have q34 := Cash.Proof.mulR _ _ _ _ _ _ q30 q33 (@Cash.Proof.ajs ℝ _ _ _)
     have q35 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q17)
     have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q35) rfl
     let q37 := Cash.Proof.pre D 1 (Cash.Proof.pre t 2 Cash.Proof.eps)
     let q38 := Cash.Proof.pre q2 1 q37
     let q39 := Cash.Proof.pre D 1 q17
     let q40 := Cash.Proof.pre q2 1 q39
     have q41 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q38) (Cash.Proof.leaf ⟨1, 0, 0⟩ q29)) (Cash.Proof.leaf ⟨2, 0, 0⟩ q40)
     have q42 := Cash.Proof.normMul _ _ _ _ _ q15 q28 (Cash.Proof.mulR _ _ _ _ _ _ q34 q36 q41)
     have q43 := Cash.Proof.normAdd _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 q2 4) q11) q42 (@Cash.Proof.ajs ℝ _ _ _)
     have q44 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q40) (@Eq.refl Bool true)
     have q45 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q38) (@Eq.refl Bool true)
     have q46 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q29) rfl
     let q47 := Cash.Proof.leaf ⟨2, 0, 0⟩ q38
     let q48 := Cash.Proof.leaf ⟨2, 0, 0⟩ q29
     have q49 := Cash.Proof.mulR _ _ _ _ _ _ q45 q46 (@Cash.Proof.aj ℝ q6 q47 q48)
     let q50 := Cash.Proof.leaf ⟨4, 0, 0⟩ q40
     have q51 := @Cash.Proof.aj ℝ q6 q50 (Cash.Proof.node q47 q48)
     have q52 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q6 q9) rfl
     have q53 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q44 q49 q51) q52 (@Cash.Proof.aj ℝ _ _ _)
     have q54 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) q43 q53
     have q55 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre q3 1 Cash.Proof.eps)
     have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q55) (@Eq.refl Bool true)
     have q57 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.normAtom ℝ q6 q3) q56
     let q58 := rexp (-t / 2)
     have q59 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
     have q60 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q6 2) q59
     let q61 := Cash.Proof.pre q58 1 Cash.Proof.eps
     have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q61) (@Eq.refl Bool true)
     have q63 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q58) q60 q62
     have q64 := @Cash.Proof.preL ℝ _ q3 Cash.Proof.eps q61 q61 1 (@Cash.Proof.epsL ℝ q6 q61)
     let q65 := Cash.Proof.pre q3 1 q61
     have q66 := @Cash.Proof.preL ℝ _ q2 (Cash.Proof.pre q3 1 Cash.Proof.eps) q61 q65 1 q64
     have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q66 (@Eq.refl Bool true)
     have q68 := Cash.Proof.normMul _ _ _ _ _ q57 (Eq.trans (@Cash.Rules.div_rule ℝ q6 q58 2) q63) q67
     let q69 := Cash.Proof.pre q2 1 q65
     have q70 := @Cash.Proof.cLeaf ℝ q6 q69 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     let q71 := Cash.Proof.leaf ⟨0, 1, 1⟩ q69
     let q72 := Cash.Proof.node q71 q47
     have q73 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q47 q71) (@Cash.Proof.aj ℝ q6 q72 q48)
     let q74 := Cash.Proof.node q72 q48
     have q75 := Cash.Proof.left1 _ _ _ _ _ q73 (@Cash.Proof.aj ℝ q6 q50 q74)
     have q76 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q50 q74) (Cash.Proof.leaf ⟨1, 0, 1⟩ q9)
     have q77 := Cash.Proof.normSub _ _ _ _ _ q54 (Cash.Proof.normNeg _ _ _ q68 q70) (Cash.Proof.left0 _ _ _ _ _ q75 q76)
     have q78 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q77 hq
     have q79 := @Cash.Proof.preL ℝ _ q2 Cash.Proof.eps q65 q65 1 (@Cash.Proof.epsL ℝ q6 q65)
     have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q79 (@Eq.refl Bool true)
     have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q64 rfl
     have q82 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (Eq.trans (@Cash.Rules.div_rule ℝ q6 q58 2) q63) q81
     have q83 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q82 q80
     have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
     have q85 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) q8 q84
     have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q35 rfl
     have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q12) rfl
     have q88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL D _ _ _ 1 q31) rfl
     have q89 := Cash.Proof.mulR _ _ _ _ _ _ q87 q88 (@Cash.Proof.aj ℝ _ _ _)
     have q90 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (Cash.Proof.leaf ⟨1, 0, 0⟩ q37)) (Cash.Proof.leaf ⟨2, 0, 0⟩ q39)
     have q91 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 D) q28 (Cash.Proof.mulR _ _ _ _ _ _ q89 q86 q90)
     have q92 := Cash.Proof.normAdd _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 1 4) q85) q91 (@Cash.Proof.aj ℝ _ _ _)
     have q93 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
     have q94 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q39) rfl
     have q95 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q12) rfl
     have q96 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q37) rfl
     have q97 := Cash.Proof.mulR _ _ _ _ _ _ q95 q96 (@Cash.Proof.aj ℝ _ _ _)
     have q98 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨4, 0, 0⟩ q39) (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q12) (Cash.Proof.leaf ⟨2, 0, 0⟩ q37))
     have q99 := Cash.Proof.mulR _ _ _ _ _ _ q93 (Cash.Proof.mulR _ _ _ _ _ _ q94 q97 q98) (@Cash.Proof.aj ℝ _ _ _)
     have q100 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) q92 q99
     have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q9) rfl
     have q102 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q39)
     have q103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q102 rfl
     have q104 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q12)
     have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q104 rfl
     have q106 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q37)
     have q107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q106 rfl
     have q108 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨2, 0, 0⟩ q12) (Cash.Proof.leaf ⟨2, 0, 0⟩ q37) (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) q48 q47 (Cash.Proof.node q47 q48) q105 q107 (@Cash.Proof.ajs ℝ q6 q48 q47)
     have q109 := Cash.Proof.mulR _ _ _ _ _ _ q101 (Cash.Proof.mulR _ _ _ _ _ _ q103 q108 q51) (@Cash.Proof.ajs ℝ _ _ _)
     have q110 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q100 q109
     have q111 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q112 := @Cash.Proof.cLeaf ℝ q6 q40 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q113 := @Cash.Proof.cLeaf ℝ q6 q38 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q114 := @Cash.Proof.cLeaf ℝ q6 q29 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     let q115 := Cash.Proof.leaf ⟨0, 2, 0⟩ q38
     let q116 := Cash.Proof.leaf ⟨0, 2, 0⟩ q29
     have q117 := @Cash.Proof.both ℝ _ q47 q48 q115 q116 Cash.Proof.z Cash.Proof.z Cash.Proof.z q113 q114 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q118 := Cash.Proof.both _ _ _ _ _ _ _ q112 q117 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q119 := Cash.Proof.both _ _ _ _ _ _ _ q118 q111 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     let q120 := Cash.Proof.leaf ⟨1, 0, 1⟩ q69
     let q121 := Cash.Proof.node q120 q115
     have q122 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q120 q115) (@Cash.Proof.aj ℝ q6 q121 q116)
     let q123 := Cash.Proof.leaf ⟨0, 4, 0⟩ q40
     let q124 := Cash.Proof.node q121 q116
     have q125 := Cash.Proof.right1 _ _ _ _ _ q122 (@Cash.Proof.aj ℝ q6 q123 q124)
     have q126 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q123 q124) (Cash.Proof.leaf ⟨0, 1, 1⟩ q9)
     have q127 := Cash.Proof.normSub _ _ _ _ _ q83 (Cash.Proof.normNeg _ _ _ q110 q119) (Cash.Proof.right0 _ _ _ _ _ q125 q126)
     have q129 := @Cash.Proof.cLeaf ℝ q6 q69 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q130 := @Cash.Proof.both ℝ _ q71 q47 q120 q115 Cash.Proof.z Cash.Proof.z Cash.Proof.z q129 q113 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q131 := @Cash.Proof.both ℝ _ q72 q48 q121 q116 Cash.Proof.z Cash.Proof.z Cash.Proof.z q130 q114 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q132 := @Cash.Proof.both ℝ _ q50 q74 q123 q124 Cash.Proof.z Cash.Proof.z Cash.Proof.z q112 q131 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q133 := Cash.Proof.both _ _ _ _ _ _ _ q132 q111 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q135 := fun (q1 : ¬q2 * (q3 * u) ≤ q2 * (2 * (1 / 4 + D * (1 + t) ^ 2))) => have q128 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q127 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
       (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q78 q128 q133) :)
     exact Classical.byContradiction q135)
  apply le_of_mul_le_mul_right _ hy
  refine hq'.trans ?_
  have hcc : 4*(D+1) ≤ C := by (set_option backward.isDefEq.respectTransparency false in
                                rename_i qi1 _ _
                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                have q4 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                                  (@Cash.Proof.azr ℝ _ _)) hp
                                have q5 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                                  (@Cash.Proof.azr ℝ _ _)) (exp_pos 1)
                                let q6 := Cash.Proof.pre D 1 Cash.Proof.eps
                                have q7 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                have q8 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 D) (@Cash.Proof.normOne ℝ q3) q7
                                have q9 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                have q10 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q6) rfl
                                have q11 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨4, 0, 0⟩ q6)
                                have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 4) q8 (Cash.Proof.mulR _ _ _ _ _ _ q9 q10 q11)
                                have q13 := Cash.Proof.normAdd _ _ _ _ _ q12 (@Cash.Proof.normAtom ℝ q3 (psi K 1)) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                have q14 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps))
                                let q15 := Cash.Proof.pre (psi K 1) 1 Cash.Proof.eps
                                let q16 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
                                have q17 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps))) q16
                                have q18 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps))) q16) (Cash.Proof.leaf
                                  ⟨4, 0, 0⟩ q6)
                                have q19 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q14 q17) q18
                                have q20 := Cash.Proof.normAdd _ _ _ _ _ q13 (@Cash.Proof.normAtom ℝ q3 (rexp 1)) q19
                                have q21 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                have q22 := @Cash.Proof.cLeaf ℝ q3 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q23 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                have q24 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q25 := Cash.Proof.both _ _ _ _ _ _ _ q23 q24 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                have q26 := Cash.Proof.both _ _ _ _ _ _ _ q25 q22 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                have q27 := Cash.Proof.both _ _ _ _ _ _ _ q26 q21 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                have q28 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps))
                                let q29 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
                                have q30 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps)) q29
                                have q31 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q23 q28) q30
                                have q32 := @Cash.Proof.azr ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps)) q29)
                                have q33 := Cash.Proof.normSub _ _ _ _ _ q12 (Cash.Proof.normNeg _ _ _ q20 q27) (Cash.Proof.both _ _ _ _ _ _ _ q31 q21 q32)
                                have q37 := fun (q1 : ¬4 * (D + 1) ≤ C) => have q34 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q33 (Cash.Proof.negLE _ _ _ q1) :); have q35 := (Cash.Proof.hadd _ _ _ _ _ q5 q34
                                  (@Cash.Proof.right0 ℝ _ _ q29 _ _ q29 q24 (@Cash.Proof.azl ℝ _ q29)) :); have q36 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q4 q35 q22 :); (Cash.Proof.hfalse q36 :)
                                exact Classical.byContradiction q37)
  rw [mul_right_comm _ ((1+t)^2), mul_assoc C _ u,
    show exp (t/2)*u = 1/2 by unfold u; rw [← mul_div_assoc, ← exp_add, neg_div, add_neg_cancel,
      exp_zero]]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _ _
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   let q6 := Cash.Proof.pre t 1 Cash.Proof.eps
   let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
   have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 t) q5 (@Cash.Proof.azr ℝ q4 q7)
   have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 ht
   have q10 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q7
   have q11 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) q9 q10
   have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q6) rfl
   have q13 := Cash.Proof.preB t _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
   let q15 := Cash.Proof.pre t 2 Cash.Proof.eps
   let q16 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
   have q17 := Cash.Proof.mulL _ _ _ _ _ _ q12 q14 (@Cash.Proof.ajs ℝ q4 q7 q16)
   have q18 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q11 q9 q17
   let q19 := Cash.Proof.pre D 1 Cash.Proof.eps
   have q20 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q21 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 D) (@Cash.Proof.normOne ℝ q4) q20
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q23 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q19) rfl
   have q24 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨4, 0, 0⟩ q19)
   have q25 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 4) q21 (Cash.Proof.mulR _ _ _ _ _ _ q22 q23 q24)
   let q26 := psi K 1
   have q27 := Cash.Proof.normAdd _ _ _ _ _ q25 (@Cash.Proof.normAtom ℝ q4 q26) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q28 := Cash.Proof.normAdd _ _ _ _ _ q27 (@Cash.Proof.normAtom ℝ q4 (rexp 1)) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q29 := @Cash.Proof.cLeaf ℝ q4 q19 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q30 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q31 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps))
   let q32 := Cash.Proof.pre q26 1 Cash.Proof.eps
   let q33 := Cash.Proof.leaf ⟨1, 0, 0⟩ q32
   have q34 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps)) q33
   have q35 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q30 q31) q34
   have q36 := @Cash.Proof.azr ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps)) q33)
   have q37 := Cash.Proof.normSub _ _ _ _ _ q28 (@Cash.Proof.normNeg ℝ _ _ _ _ q25 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q19 _ _ rfl) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)))
     (Cash.Proof.both _ _ _ _ _ _ _ q35 q29 q36)
   have q38 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q37 hcc
   have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q6) rfl
   have q41 := Cash.Proof.mulR _ _ _ _ _ _ q40 q14 (@Cash.Proof.ajs ℝ q4 q7 q16)
   have q42 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q16
   have q43 := @Cash.Proof.aLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q44 := Cash.Proof.both _ _ _ _ _ _ _ q42 q43 (@Cash.Proof.aj ℝ _ _ _)
   have q45 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q39 q12 q10) q41 q44
   have q46 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q11 q11 q45
   have q47 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps)
   have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
   have q49 := Cash.Proof.preL (rexp 1) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q15)
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
   have q51 := Cash.Proof.mulR _ _ _ _ _ _ q48 q50 (@Cash.Proof.aj ℝ _ _ _)
   have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q32) rfl
   have q53 := Cash.Proof.preL q26 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q15)
   have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
   let q55 := Cash.Proof.pre q26 1 q15
   let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
   have q57 := Cash.Proof.mulR _ _ _ _ _ _ q52 q54 (@Cash.Proof.ajs ℝ q4 q33 q56)
   have q58 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps)) q56
   let q59 := Cash.Proof.pre (rexp 1) 1 q15
   let q60 := Cash.Proof.leaf ⟨1, 0, 0⟩ q59
   let q61 := Cash.Proof.node q56 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps))
   let q62 := Cash.Proof.node q60 q33
   have q63 := Cash.Proof.both _ _ _ _ _ _ _ q58 (@Cash.Proof.aj ℝ q4 q60 q33) (@Cash.Proof.aj ℝ q4 q61 q62)
   have q64 := Cash.Proof.preL (rexp 1) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q6)
   have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q64 rfl
   have q66 := Cash.Proof.preL q26 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q6)
   have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q66 rfl
   let q68 := Cash.Proof.pre (rexp 1) 1 q6
   let q69 := Cash.Proof.leaf ⟨2, 0, 0⟩ q68
   let q70 := Cash.Proof.pre q26 1 q6
   let q71 := Cash.Proof.leaf ⟨2, 0, 0⟩ q70
   have q72 := Cash.Proof.mulL _ _ _ _ _ _ q65 q67 (@Cash.Proof.ajs ℝ q4 q69 q71)
   have q73 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q61 q62) (Cash.Proof.node q71 q69)
   have q74 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q51 q57 q63) q72 q73
   have q75 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q38 q46 q74
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q77 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 4) q76
   have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q79 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q77 q78
   have q80 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q6)
   have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q80 rfl
   have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q19) rfl
   have q83 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q15)
   have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q83 rfl
   have q85 := Cash.Proof.mulR _ _ _ _ _ _ q82 q84 (@Cash.Proof.ajs ℝ _ _ _)
   let q86 := Cash.Proof.pre D 1 q15
   let q87 := Cash.Proof.pre D 1 q6
   have q88 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q86) (Cash.Proof.leaf ⟨1, 0, 0⟩ q19)) (Cash.Proof.leaf ⟨2, 0, 0⟩ q87)
   have q89 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 D) (@Cash.Proof.powDouble ℝ _ _ 1 _ _ (@Cash.Proof.normPowOne ℝ _ _ _ (@Cash.Proof.normAdd ℝ _ _ t _ q7 _ (@Cash.Proof.normOne ℝ q4)
     (@Cash.Proof.normAtom ℝ q4 t) q10)) q45) (Cash.Proof.mulR _ _ _ _ _ _ q85 q81 q88)
   have q90 := Cash.Proof.normAdd _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 1 4) q79) q89 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q91 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q87) rfl
   have q93 := Cash.Proof.mulR _ _ _ _ _ _ q91 q92 (@Cash.Proof.aj ℝ _ _ _)
   have q94 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q86) rfl
   have q95 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q19) rfl
   have q96 := Cash.Proof.mulR _ _ _ _ _ _ q94 q95 (@Cash.Proof.aj ℝ _ _ _)
   let q97 := Cash.Proof.leaf ⟨4, 0, 0⟩ q87
   let q98 := Cash.Proof.leaf ⟨2, 0, 0⟩ q86
   let q99 := Cash.Proof.leaf ⟨2, 0, 0⟩ q19
   let q100 := Cash.Proof.node q98 q99
   have q101 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q97) q100
   have q102 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) q90 (Cash.Proof.mulR _ _ _ _ _ _ q93 q96 q101)
   have q103 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q104 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 2) q103
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q106 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q104 q105
   have q107 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q19) rfl
   have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q32) rfl
   have q109 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q47 rfl
   have q111 := Cash.Proof.mulL _ _ _ _ _ _ q109 q110 (@Cash.Proof.aj ℝ _ _ _)
   let q112 := Cash.Proof.leaf ⟨1, 0, 1⟩ q32
   have q113 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps))) q112
   have q114 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps))) q112) q99
   have q115 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q111 q108 q113) q107 q114
   have q116 := Cash.Proof.normMul _ _ _ _ _ q28 (Eq.trans (@Cash.Rules.div_rule ℝ q4 1 2) q106) q115
   have q117 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q47 rfl
   have q119 := Cash.Proof.mulL _ _ _ _ _ _ q117 q118 (@Cash.Proof.aj ℝ _ _ _)
   have q120 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q15) rfl
   have q121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q49 rfl
   have q122 := Cash.Proof.mulL _ _ _ _ _ _ q120 q121 (@Cash.Proof.ajs ℝ _ _ _)
   let q123 := Cash.Proof.leaf ⟨1, 0, 1⟩ q59
   let q124 := Cash.Proof.leaf ⟨2, 0, 0⟩ q15
   have q125 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps))) (Cash.Proof.node q123 q124)
   have q126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q32) rfl
   have q127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q53 rfl
   let q128 := Cash.Proof.leaf ⟨1, 0, 1⟩ q55
   have q129 := Cash.Proof.mulR _ _ _ _ _ _ q126 q127 (@Cash.Proof.ajs ℝ q4 q112 q128)
   have q130 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps)) q128
   let q131 := Cash.Proof.node q128 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps))
   have q132 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q131
   let q133 := Cash.Proof.node q112 q124
   have q134 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q124 q112) (@Cash.Proof.aj ℝ q4 q123 q133)
   let q135 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q131
   let q136 := Cash.Proof.node q123 q133
   have q137 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q130 q132) q134 (@Cash.Proof.aj ℝ q4 q135 q136)
   have q138 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q119 q122 q125) q129 q137
   have q139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q66 rfl
   have q140 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q6) rfl
   have q141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q64 rfl
   have q142 := Cash.Proof.mulL _ _ _ _ _ _ q140 q141 (@Cash.Proof.ajs ℝ _ _ _)
   let q143 := Cash.Proof.leaf ⟨1, 0, 0⟩ q68
   let q144 := Cash.Proof.leaf ⟨4, 0, 0⟩ q6
   let q145 := Cash.Proof.node q143 q144
   let q146 := Cash.Proof.leaf ⟨1, 0, 0⟩ q70
   have q147 := Cash.Proof.mulL _ _ _ _ _ _ q142 q139 (@Cash.Proof.ajs ℝ q4 q145 q146)
   have q148 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q135 q136) (Cash.Proof.node q146 q145)
   let q149 := Cash.Proof.node q124 q97
   have q150 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q124 q97) (@Cash.Proof.aj ℝ q4 q112 q149)
   let q151 := Cash.Proof.node q112 q149
   have q152 := Cash.Proof.left1 _ _ _ _ _ q150 (@Cash.Proof.aj ℝ q4 q123 q151)
   let q153 := Cash.Proof.node q123 q151
   have q154 := Cash.Proof.left1 _ _ _ _ _ q152 (@Cash.Proof.aj ℝ q4 q135 q153)
   let q155 := Cash.Proof.node q99 q144
   have q156 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q144 q99) (@Cash.Proof.aj ℝ q4 q143 q155)
   let q157 := Cash.Proof.node q98 q146
   let q158 := Cash.Proof.node q143 q155
   have q159 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q146 q98) q156 (@Cash.Proof.aj ℝ q4 q157 q158)
   have q160 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q135 q153) (Cash.Proof.node q157 q158)
   have q161 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q19) rfl
   have q162 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q83 rfl
   have q163 := Cash.Proof.mulR _ _ _ _ _ _ q161 q162 (@Cash.Proof.ajs ℝ q4 q99 q98)
   have q164 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q80 rfl
   have q165 := @Cash.Proof.mulR ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q16) (Cash.Proof.leaf ⟨2, 0, 0⟩ q6) q99 q100 q97 (Cash.Proof.node q97 q100) q163 q164 (@Cash.Proof.ajs ℝ q4 q100 q97)
   have q166 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q138 q147 q148) q165 (Cash.Proof.both _ _ _ _ _ _ _ q154 q159 q160)
   have q167 := Cash.Proof.normMul _ _ _ _ _ q116 (@Cash.Proof.powDouble ℝ _ _ 1 _ _ (@Cash.Proof.normPowOne ℝ _ _ _ (@Cash.Proof.normAdd ℝ _ _ t _ q7 _ (@Cash.Proof.normOne ℝ q4) (@Cash.Proof.normAtom ℝ q4 t) q10)) q45) q166
   have q168 := @Cash.Proof.cLeaf ℝ q4 q59 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q169 := @Cash.Proof.cLeaf ℝ q4 q32 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q170 := @Cash.Proof.cLeaf ℝ q4 q15 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q171 := @Cash.Proof.cLeaf ℝ q4 q87 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q172 := Cash.Proof.both _ _ _ _ _ _ _ q170 q171 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q173 := Cash.Proof.both _ _ _ _ _ _ _ q169 q172 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q174 := Cash.Proof.both _ _ _ _ _ _ _ q168 q173 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q175 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q176 := @Cash.Proof.cLeaf ℝ q4 q55 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q177 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   let q178 := Cash.Proof.leaf ⟨0, 1, 1⟩ q55
   have q179 := @Cash.Proof.both ℝ _ q128 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps)) q178 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps)) Cash.Proof.z Cash.Proof.z Cash.Proof.z q176 q177
     (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q180 := Cash.Proof.both _ _ _ _ _ _ _ q175 q179 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q181 := Cash.Proof.both _ _ _ _ _ _ _ q180 q174 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q182 := @Cash.Proof.cLeaf ℝ q4 q86 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q183 := @Cash.Proof.cLeaf ℝ q4 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q184 := Cash.Proof.leaf ⟨0, 1, 0⟩ q70
   have q185 := @Cash.Proof.both ℝ _ q98 q146 (Cash.Proof.leaf ⟨0, 2, 0⟩ q86) q184 Cash.Proof.z Cash.Proof.z Cash.Proof.z q182 q183 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q186 := @Cash.Proof.cLeaf ℝ q4 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q187 := @Cash.Proof.cLeaf ℝ q4 q19 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q188 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q189 := Cash.Proof.both _ _ _ _ _ _ _ q187 q188 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q190 := Cash.Proof.both _ _ _ _ _ _ _ q186 q189 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q191 := Cash.Proof.both _ _ _ _ _ _ _ q185 q190 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q192 := Cash.Proof.both _ _ _ _ _ _ _ q181 q191 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   let q193 := Cash.Proof.leaf ⟨0, 2, 0⟩ q15
   have q194 := Cash.Proof.right1 _ _ _ _ _ q171 (@Cash.Proof.azr ℝ q4 q193)
   let q195 := Cash.Proof.leaf ⟨0, 1, 1⟩ q32
   have q196 := Cash.Proof.right1 _ _ _ _ _ q194 (@Cash.Proof.aj ℝ q4 q195 q193)
   let q197 := Cash.Proof.leaf ⟨0, 1, 1⟩ q59
   let q198 := Cash.Proof.node q195 q193
   have q199 := Cash.Proof.right1 _ _ _ _ _ q196 (@Cash.Proof.aj ℝ q4 q197 q198)
   have q200 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) (⟨0, 3, 1⟩) rfl
   let q201 := Cash.Proof.node q178 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps))
   have q202 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 3, 1⟩ Cash.Proof.eps) q201
   have q203 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 3, 1⟩ Cash.Proof.eps) q201) (Cash.Proof.node q197 q198)
   have q204 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q200 q202) q199 q203
   have q205 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q86) q184 q98 Cash.Proof.z q184 q182 (@Cash.Proof.azl ℝ q4 q184)
   let q206 := Cash.Proof.leaf ⟨0, 4, 0⟩ q6
   have q207 := Cash.Proof.right0 _ _ _ _ _ q187 (@Cash.Proof.azl ℝ q4 q206)
   let q208 := Cash.Proof.leaf ⟨0, 1, 0⟩ q68
   have q209 := Cash.Proof.right1 _ _ _ _ _ q207 (@Cash.Proof.aj ℝ q4 q208 q206)
   have q210 := @Cash.Proof.aj ℝ q4 q184 (Cash.Proof.node q208 q206)
   have q211 := Cash.Proof.both _ _ _ _ _ _ _ q204 (Cash.Proof.both _ _ _ _ _ _ _ q205 q209 q210) (@Cash.Proof.aj ℝ _ _ _)
   have q212 := Cash.Proof.normSub _ _ _ _ _ q102 (Cash.Proof.normNeg _ _ _ q167 q192) q211
   have q214 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 1⟩) (⟨2, 0, 0⟩) (⟨0, 3, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q215 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q55) (@Eq.refl Bool true)
   have q216 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) q47 rfl
   let q217 := Cash.Proof.leaf ⟨0, 1, 0⟩ q55
   have q218 := @Cash.Proof.aj ℝ q4 q217 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps))
   have q219 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 3, 0⟩ Cash.Proof.eps) (Cash.Proof.node q217 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps)))
   have q220 := Cash.Proof.mulL _ _ _ _ _ _ q214 (Cash.Proof.mulL _ _ _ _ _ _ q215 q216 q218) q219
   have q221 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q59) rfl
   have q222 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q32) rfl
   have q223 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q4 q15) rfl
   have q224 := Cash.Proof.mulL _ _ _ _ _ _ q222 q223 (@Cash.Proof.aj ℝ _ _ _)
   let q225 := Cash.Proof.leaf ⟨0, 4, 0⟩ q15
   have q226 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q59) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q32) q225)
   have q227 := Cash.Proof.mulL _ _ _ _ _ _ q220 (Cash.Proof.mulL _ _ _ _ _ _ q221 q224 q226) (@Cash.Proof.aj ℝ _ _ _)
   have q228 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q70) (@Eq.refl Bool true)
   have q229 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q68) rfl
   have q230 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q4 q6) rfl
   have q231 := Cash.Proof.mulL _ _ _ _ _ _ q229 q230 (@Cash.Proof.aj ℝ _ _ _)
   let q232 := Cash.Proof.leaf ⟨0, 8, 0⟩ q6
   have q233 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ q70) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ q68) q232)
   have q234 := Cash.Proof.mulL _ _ _ _ _ _ q227 (Cash.Proof.mulL _ _ _ _ _ _ q228 q231 q233) (@Cash.Proof.aj ℝ _ _ _)
   have q236 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 3, 0⟩ Cash.Proof.eps) q225
   have q237 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨0, 3, 0⟩ Cash.Proof.eps)
   have q238 := @Cash.Proof.cLeaf ℝ q4 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q239 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q240 := @Cash.Proof.both ℝ _ q56 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps)) q217 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps)) Cash.Proof.z Cash.Proof.z Cash.Proof.z q238 q239
     (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q241 := @Cash.Proof.cLeaf ℝ q4 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q242 := @Cash.Proof.cLeaf ℝ q4 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q243 := Cash.Proof.right0 _ _ _ _ _ q242 (@Cash.Proof.azl ℝ q4 q225)
   have q244 := Cash.Proof.both _ _ _ _ _ _ _ q241 q243 (@Cash.Proof.azl ℝ q4 q225)
   have q245 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q240 q237) q244 q236
   have q246 := @Cash.Proof.cLeaf ℝ q4 q70 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q247 := @Cash.Proof.cLeaf ℝ q4 q68 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q248 := Cash.Proof.right0 _ _ _ _ _ q247 (@Cash.Proof.azl ℝ q4 q232)
   have q249 := Cash.Proof.both _ _ _ _ _ _ _ q246 q248 (@Cash.Proof.azl ℝ q4 q232)
   have q250 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 3, 0⟩ Cash.Proof.eps) q225) q232
   have q252 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q6) rfl
   have q253 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q254 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q15) rfl
   have q255 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨3, 0, 0⟩ q15)
   let q256 := Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨3, 0, 0⟩ q15)
   have q257 := @Cash.Proof.aj ℝ q4 q256 (Cash.Proof.leaf ⟨6, 0, 0⟩ q6)
   have q258 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q253 q254 q255) q252 q257
   have q259 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q46 (@Cash.Proof.hpos ℝ q4 (⟨3, 0, 0⟩) rfl) q258
   have q260 := @Cash.Proof.aLeaf ℝ q4 q6 (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) rfl
   let q261 := Cash.Proof.leaf ⟨7, 0, 0⟩ q6
   have q262 := @Cash.Proof.left1 ℝ _ q256 (Cash.Proof.leaf ⟨6, 0, 0⟩ q6) q7 q261 (Cash.Proof.node q256 q261) q260 (@Cash.Proof.aj ℝ q4 q256 q261)
   have q263 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q259 q9 q262
   have q264 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
   have q265 := @Cash.Proof.aLeaf ℝ q4 q15 (⟨0, 4, 0⟩) (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q266 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
   have q267 := @Cash.Proof.aLeaf ℝ q4 q6 (⟨0, 8, 0⟩) (⟨7, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q268 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
   have q269 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q264 q265 q266) q267 q268
   have q271 := @Cash.Proof.cLeaf ℝ q4 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q272 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q273 := Cash.Proof.both _ _ _ _ _ _ _ q271 q272 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q275 := fun (q1 : ¬2 * (1 / 4 + D * (1 + t) ^ 2) ≤ C * (1 / 2) * (1 + t) ^ 2) => have q213 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q212 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q235 := (Cash.Proof.hmul _ _ _ _ _ q213
     (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q234 :); have q251 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q75 q235 (Cash.Proof.both _ _ _ _ _ _ _ q245 q249 q250) :);
     have q270 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q251 q263 q269 :); have q274 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q18 q270 q273 :); (Cash.Proof.hfalse q274 :)
   exact Classical.byContradiction q275)

end OAI.NumberTheory.RankCircuits.Zeta
