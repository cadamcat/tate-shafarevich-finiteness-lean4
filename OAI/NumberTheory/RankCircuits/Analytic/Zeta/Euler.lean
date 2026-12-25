-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Mellin
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Pr
public import OAI.NumberTheory.RankCircuits.Analytic.DirSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Euler evaluation of the real moments. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta


open DirSeries PNT NumberField Real
open scoped ENNReal

variable (K : Type*) [Field K]

def coeff (q : PP) : ℝ :=
  if ffac K q.p ∣ q.k then ffac K q.p * (gfac K q.p : ℝ) else 0

def von (q : PP) := coeff K q * logp q.p
def lc (q : PP) := coeff K q / q.k

def logits := total (fun q ↦ (lc K q : ℂ))
def pitch := total (fun q ↦ (von K q : ℂ))

lemma coeff_nonneg (q : PP) : 0 ≤ coeff K q := by unfold coeff; split <;> positivity
lemma von_nonneg (q : PP) : 0 ≤ von K q := mul_nonneg (coeff_nonneg K q) (logp_pos _).le
lemma lc_nonneg (q : PP) : 0 ≤ lc K q := div_nonneg (coeff_nonneg K q) (by positivity)

lemma coeff_rat (q : PP) : coeff ℚ q = 1 := by simp [coeff, ffac_rat, gfac_rat]

lemma diff_lc :
    DirSeries.diff (fun q ↦ (lc K q : ℂ)) = fun q ↦ (von K q : ℂ) := by
  funext q
  rw [DirSeries.diff, ← Complex.ofReal_mul]
  congr 1
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1
   let qq3 : ℝ := Nat.cast (PP.k q)
   let qq4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let qq5 := Cash.Proof.pre qq3 1 Cash.Proof.eps
   have qq6 := @Cash.Proof.cLeaf ℝ qq4 qq5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq3) qq6
   have qq8 := @Cash.Proof.azl ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq5)
   have qq9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq4) qq7 qq8
   have qq11 := fun (qq2 : qq3 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq9 qq2
   let qq13 := qq3⁻¹
   have qq14 := @Cash.Proof.epsL ℝ qq4 (Cash.Proof.pre qq13 1 Cash.Proof.eps)
   have qq15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq3 _ _ _ 1 qq14) rfl
   have qq16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq3) (@Cash.Proof.normAtom ℝ qq4 qq13) qq15
   have qq17 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre qq3 1 (Cash.Proof.pre qq13 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq4) (Cash.Proof.normNeg _ _ _ qq16 qq17) (@Cash.Proof.aj ℝ _ _ _)
   have qq20 := fun (qq12 : qq3 * qq13 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq18 qq12
   have qq21 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq4 qq3))
   have qq23 := @Cash.Proof.azl ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have qq24 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ qq4) (@Cash.Proof.normOne ℝ qq4) qq23
   have qq25 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq26 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ qq24 qq25
   have qq27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq3) qq26 (@Cash.Proof.ajs ℝ _ _ _)
   have qq28 := @Cash.Proof.sendGap ℝ qq4 ℕ (Cash.embeddingNat ℝ) 0 (PP.k q) rfl (PP.k_pos q)
   have qq29 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ qq27 qq28) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ qq25 (@Cash.Proof.azl ℝ _ _))
   have qq30 := @Cash.Proof.cLeaf ℝ qq4 qq5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq32 := fun (qq22 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ qq5)) => have qq31 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq22 qq29 qq30 :); (Cash.Proof.hfalse qq31 :)
   have qq33 := Or.resolve_left (Or.imp qq11 qq20 (And.right (And.right qq21))) qq32
   let qq34 := Cash.Proof.pre (logp (PP.p q)) 1 Cash.Proof.eps
   have qq35 := Cash.Proof.preL qq13 _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq34)
   let qq36 := coeff K q
   have qq37 := Cash.Proof.preR qq36 _ _ _ 1 (Cash.Proof.preL qq3 _ _ _ 1 qq35)
   have qq38 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq37 rfl
   let qq39 := Cash.Proof.pre qq36 1 qq34
   have qq40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq39) (@Eq.refl Bool true)
   let qq41 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq39
   let qq42 := Cash.Proof.pre qq36 1 (Cash.Proof.pre qq3 1 (Cash.Proof.pre qq13 1 qq34))
   let qq43 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq42
   have qq44 := Cash.Proof.mulL _ _ _ _ _ _ qq40 qq38 (@Cash.Proof.ajs ℝ qq4 qq41 qq43)
   have qq46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq36 _ _ _ 1 qq14) rfl
   have qq47 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq36) (@Cash.Proof.normAtom ℝ qq4 qq13) qq46
   have qq48 := Eq.trans (@Cash.Rules.div_rule ℝ qq4 qq36 qq3) qq47
   have qq49 := Cash.Proof.preL qq3 _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq34)
   have qq50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq49 rfl
   have qq51 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq3) (@Cash.Proof.normAtom ℝ qq4 (logp (PP.p q))) qq50
   have qq52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ qq36 _ _ _ 1 (@Cash.Proof.preR ℝ _ qq3 _ qq34 _ 1 qq35)) rfl
   have qq53 := @Cash.Proof.cLeaf ℝ qq4 qq42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq54 := lc K q * (qq3 * logp (PP.p q))
   let qq55 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq42
   have qq56 := @Cash.Proof.normNeg ℝ _ qq54 qq55 qq43 (Cash.Proof.normMul _ _ _ _ _ qq48 qq51 qq52) qq53
   have qq57 := Cash.Proof.preL qq36 _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq34)
   have qq58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq57 rfl
   have qq59 := @Cash.Proof.normMul ℝ _ qq36 (logp (PP.p q)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq36 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq34) qq41 (@Cash.Proof.normAtom ℝ qq4 qq36) (@Cash.Proof.normAtom ℝ qq4 (logp
     (PP.p q))) qq58
   have qq60 := Cash.Proof.normSub _ _ _ _ _ qq59 qq56 (@Cash.Proof.ajs ℝ qq4 qq41 qq43)
   have qq61 := fun (qq45 : Cash.Proof.cmp Cash.Proof.Kind.gt (lc K q * PP.y q) (von K q)) => Cash.Proof.certify _ _ _ _ qq60 qq45
   have qq63 := @Cash.Proof.cLeaf ℝ qq4 qq39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq64 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq39
   have qq65 := @Cash.Proof.normNeg ℝ _ (qq36 * logp (PP.p q)) qq41 qq64 qq59 qq63
   have qq66 := Cash.Proof.normSub qq54 _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ qq48 qq51 qq52) qq65 (@Cash.Proof.aj ℝ qq4 qq55 qq64)
   have qq67 := fun (qq62 : Cash.Proof.cmp Cash.Proof.Kind.gt (von K q) (lc K q * PP.y q)) => Cash.Proof.certify _ _ _ _ qq66 qq62
   let qq69 := Cash.Proof.node qq43 qq41
   have qq70 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq42) (@Eq.refl Bool true)
   have qq71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq39) (@Eq.refl Bool true)
   have qq72 := @Cash.Proof.mulL ℝ _ qq43 qq41 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq55 qq64 (Cash.Proof.node qq55 qq64) qq70 qq71 (@Cash.Proof.aj ℝ qq4 qq55 qq64)
   have qq73 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ qq33 qq44) qq72
   have qq74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq42) rfl
   have qq75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq39) rfl
   have qq76 := @Cash.Proof.mulL ℝ _ qq55 qq64 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq43 qq41 qq69 qq74 qq75 (@Cash.Proof.aj ℝ qq4 qq43 qq41)
   have qq77 := @Cash.Proof.heqMul ℝ _ (Cash.Proof.node qq55 qq64) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq69 qq73 qq76
   have qq78 := @Cash.Proof.cLeaf ℝ qq4 qq42 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq79 := Cash.Proof.both _ _ _ _ _ _ _ qq78 qq63 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
   have qq81 := fun (qq68 : Cash.Proof.Holds Cash.Proof.Kind.gt qq69) => have qq80 := (Cash.Proof.hadd _ _ _ _ _ qq68 (Cash.Proof.heqMul _ _ _ qq77 qq72) qq79 :); (Cash.Proof.hfalse qq80 :)
   have qq84 := fun (qq1 : ¬lc K q * PP.y q = von K q) => have qq82 := (Or.resolve_left (Or.imp qq61 qq67 (Cash.Proof.neCases _ _ _ qq1)) qq81 :); have qq83 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq33 qq44) qq82 qq79 :);
     (Cash.Proof.hfalse qq83 :)
   exact Classical.byContradiction qq84)

variable [NumberField K] [IsGalois ℚ K] {σ : ℝ}

lemma coeff_le (q : PP) : coeff K q ≤ d K := by
  unfold coeff
  split
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 qqi2 qqi3 _
     let qq2 : ℝ := Nat.cast (ffac K (PP.p q))
     let qq3 : ℝ := Nat.cast (gfac K (PP.p q))
     let qq4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have qq5 := @Cash.Proof.epsL ℝ qq4 (Cash.Proof.pre qq3 1 Cash.Proof.eps)
     have qq6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq2 _ _ _ 1 qq5) rfl
     have qq7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) (@Cash.Proof.normAtom ℝ qq4 qq3) qq6
     have qq8 := @to_charZero _ _ qqi2
     let qq9 := Module.finrank ℚ K
     have qq10 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (Nat.cast qq9) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 (Nat.cast qq9)) qq10
     let qq12 := Cash.Proof.pre qq2 1 (Cash.Proof.pre qq3 1 Cash.Proof.eps)
     have qq13 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq12) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast qq9) 1 Cash.Proof.eps))
     have qq15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (Nat.cast qq9)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
       (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ qq4 qq9)
     let qq17 := efac K (PP.p q)
     have qq18 := @Cash.Proof.azl ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     have qq19 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ qq4) (@Cash.Proof.normOne ℝ qq4) qq18
     have qq20 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq21 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ qq19 qq20
     have qq22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (Nat.cast qq17)) qq21 (@Cash.Proof.ajs ℝ _ _ _)
     have qq23 := @Cash.Proof.sendGap ℝ qq4 ℕ (Cash.embeddingNat ℝ) 0 qq17 rfl (@efac_pos _ _ qqi2 qqi3 (PP.p q))
     have qq24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq12) (@Eq.refl Bool true)
     let qq25 : ℝ := Cash.Proof.pre (Nat.cast qq17) 1 Cash.Proof.eps
     have qq26 := Cash.Proof.preL qq3 _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq25)
     have qq27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq2 _ _ _ 1 qq26) (@Eq.refl Bool true)
     let qq28 := Cash.Proof.pre qq2 1 (Cash.Proof.pre qq3 1 qq25)
     have qq29 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq12) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq28)
     have qq31 := @Cash.Rules.castNatMul ℝ qq4 qq17 (ffac K (PP.p q) * gfac K (PP.p q))
     have qq32 := Cash.Proof.preR qq3 _ _ _ 1 (@Cash.Proof.epsR ℝ qq4 qq25)
     have qq33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR qq2 _ _ _ 1 qq32) (@Eq.refl Bool true)
     have qq34 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (Nat.cast qq17)) (@Eq.trans ℝ _ _ _ (@Cash.Rules.castNatMul ℝ _ _ _) qq7) qq33
     have qq35 := @Cash.Proof.cLeaf ℝ qq4 qq28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq36 := @Cash.Proof.normNeg ℝ _ (Nat.cast (qq17 * (ffac K (PP.p q) * gfac K (PP.p q)))) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq28) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq28) (Eq.trans qq31 qq34) qq35
     have qq37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (Nat.cast qq9)) qq36 (@Cash.Proof.ajs ℝ _ _ _)
     have qq38 := @Cash.Proof.sendCmp ℝ qq4 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.eq (qq17 * (ffac K (PP.p q) * gfac K (PP.p q))) qq9 (@factor_count _ _ qqi2 qqi3 (PP.p q))
     have qq41 := fun (qq1 : ¬qq2 * qq3 ≤ d K) => have qq14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq7 qq11 qq13) (@Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq16 := (Cash.Proof.hadd _ _ _ _ _ qq14 qq15
       (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) :); have qq30 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ qq16 (Cash.Proof.certify _ _ _ _ qq22 qq23)
       (Cash.Proof.mulR _ _ _ _ _ _ qq24 qq27 qq29) :); have qq39 := (Cash.Proof.hadd _ _ _ _ _ qq14 (Cash.Proof.certify _ _ _ _ qq37 qq38) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
       (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have qq40 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq30 qq39 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq12 _ _
       (@Eq.refl Bool true)) qq35 (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse qq40 :)
     exact Classical.byContradiction qq41)
  exact (d_pos K).le

lemma abs_lc (hs : 1 < σ) : Abs (fun q ↦ (lc K q : ℂ)) σ :=
  abs_of_bound hs _ (d_pos K).le fun q ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (lc_nonneg K q)]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 qqi2 qqi3
     let qq2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have qq3 := @Cash.Proof.certify _ qq2 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
       (@coeff_nonneg K qqi1 q)
     let qq4 : ℝ := Nat.cast (PP.k q)
     have qq5 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     have qq6 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ qq2) (@Cash.Proof.normOne ℝ qq2) qq5
     have qq7 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq8 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ qq6 qq7
     have qq9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 qq4) qq8 (@Cash.Proof.ajs ℝ _ _ _)
     have qq10 := @Cash.Proof.sendGap ℝ qq2 ℕ (Cash.embeddingNat ℝ) 0 (PP.k q) rfl (PP.k_pos q)
     let qq11 := coeff K q
     let qq12 := Cash.Proof.pre qq11 1 Cash.Proof.eps
     have qq13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq2 qq12) rfl
     let qq14 := Cash.Proof.pre qq4 1 Cash.Proof.eps
     have qq15 := Cash.Proof.preL qq11 _ _ _ 1 (@Cash.Proof.epsL ℝ qq2 qq14)
     have qq16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq15 rfl
     let qq17 := Cash.Proof.pre qq11 1 qq14
     have qq18 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq12) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq17)
     have qq19 := Cash.Proof.hmul _ _ _ _ _ qq3 (Cash.Proof.certify _ _ _ _ qq9 qq10) (Cash.Proof.mulR _ _ _ _ _ _ qq13 qq16 qq18)
     have qq20 := @Cash.Proof.cLeaf ℝ qq2 qq12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 qq11) qq20
     let qq22 := Cash.Proof.pre (d K) 1 Cash.Proof.eps
     have qq23 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq22) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq12)
     have qq24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (d K)) qq21 qq23
     have qq25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq24 (@coeff_le _ _ qqi2 qqi3 q)
     have qq26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq2 qq12) rfl
     have qq27 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq15 rfl
     let qq28 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq12
     let qq29 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq17
     have qq30 := Cash.Proof.mulR _ _ _ _ _ _ qq26 qq27 (@Cash.Proof.ajs ℝ qq2 qq28 qq29)
     have qq31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq2 qq22) rfl
     have qq32 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ qq2 qq14)
     have qq33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq32 rfl
     let qq34 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d K) 1 qq14)
     have qq35 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq22) qq34
     have qq36 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.node qq29 qq28) (Cash.Proof.node qq34 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq22))
     have qq37 := Cash.Proof.mulL _ _ _ _ _ _ qq30 (Cash.Proof.mulR _ _ _ _ _ _ qq31 qq33 qq35) qq36
     have qq38 := Cash.Proof.hmul _ _ _ _ _ qq25 (Cash.Proof.certify _ _ _ _ qq9 qq10) qq37
     let qq39 := Cash.Proof.pre qq4⁻¹ 1 Cash.Proof.eps
     have qq40 := Cash.Proof.preL qq11 _ _ _ 1 (@Cash.Proof.epsL ℝ qq2 qq39)
     have qq41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq40 rfl
     have qq42 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 qq11) (@Cash.Proof.normAtom ℝ qq2 (qq4⁻¹)) qq41
     have qq43 := Eq.trans (@Cash.Rules.div_rule ℝ qq2 qq11 qq4) qq42
     have qq44 := @Cash.Proof.cLeaf ℝ qq2 qq22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq45 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 (d K)) qq44
     have qq46 := Cash.Proof.normSub _ _ _ _ _ qq43 qq45 (@Cash.Proof.aj ℝ _ _ _)
     let qq48 := Cash.Proof.pre qq11 1 qq39
     have qq49 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq2 qq48) (@Eq.refl Bool true)
     have qq50 := Cash.Proof.preL qq4 _ _ _ 1 (@Cash.Proof.epsL ℝ qq2 qq39)
     have qq51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR qq11 _ _ _ 1 qq50) (@Eq.refl Bool true)
     let qq52 := Cash.Proof.pre qq4 1 qq39
     let qq53 := Cash.Proof.pre qq11 1 qq52
     have qq54 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq48) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq53)
     have qq55 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq2 qq22) rfl
     have qq56 := Cash.Proof.preR (d K) _ _ _ 1 (@Cash.Proof.epsR ℝ qq2 qq14)
     have qq57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq56 rfl
     have qq58 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq22) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (d K) 1 qq14))
     have qq59 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq49 qq51 qq54) (Cash.Proof.mulL _ _ _ _ _ _ qq55 qq57 qq58) (@Cash.Proof.aj ℝ _ _ _)
     have qq63 := @Cash.Proof.cLeaf ℝ qq2 qq14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq64 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 qq4) qq63
     have qq65 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq14)
     have qq66 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq2) qq64 qq65
     have qq68 := fun (qq62 : qq4 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq66 qq62
     have qq70 := @Cash.Proof.cLeaf ℝ qq2 qq52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq50 rfl
     have qq72 := @Cash.Proof.normMul ℝ _ qq4 (qq4⁻¹) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq14) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq39) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq52) (@Cash.Proof.normAtom ℝ qq2 qq4) (@Cash.Proof.normAtom ℝ qq2 (qq4⁻¹)) qq71
     have qq73 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq52)
     have qq74 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq2) (Cash.Proof.normNeg _ _ _ qq72 qq70) qq73
     have qq76 := fun (qq69 : qq4 * qq4⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq74 qq69
     have qq77 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq2 qq4))
     have qq79 := @Cash.Proof.cLeaf ℝ qq2 qq14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq80 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ qq2 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ qq9 qq10) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ qq7 (@Cash.Proof.azl ℝ _ _))
     have qq82 := fun (qq78 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ qq14)) => have qq81 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq78 qq80 qq79 :); (Cash.Proof.hfalse qq81 :)
     have qq83 := Or.resolve_left (Or.imp qq68 qq76 (And.right (And.right qq77))) qq82
     have qq84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq2 qq12) rfl
     have qq85 := @Cash.Proof.preR ℝ _ qq11 qq52 Cash.Proof.eps qq52 1 (@Cash.Proof.epsR ℝ qq2 qq52)
     have qq86 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq85 (@Eq.refl Bool true)
     have qq87 := @Cash.Proof.aj ℝ qq2 qq28 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq53)
     have qq88 := Cash.Proof.heqMul _ _ _ qq83 (Cash.Proof.mulL _ _ _ _ _ _ qq84 qq86 qq87)
     have qq89 := Cash.Proof.hadd _ _ _ _ _ qq88 qq25 (@Cash.Proof.both ℝ _ qq28 _ _ _ _ _ _ qq20 (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.azl ℝ _ _))
     have qq93 := fun (qq1 : ¬lc K q ≤ d K) => have qq47 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq46 (Cash.Proof.negLE _ _ _ qq1) :); have qq60 := (Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.certify _ _ _ _ qq9 qq10) qq47 qq59 :);
       have qq61 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq60 qq47 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq48 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _))
       (@Cash.Proof.left1 ℝ _ _ _ _ _ _ qq44 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have qq90 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq61 qq89 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
       (@Cash.Proof.cLeaf ℝ _ qq53 _ _ (@Eq.refl Bool true)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.azl ℝ _ _)) :); have qq91 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq38 qq90 (@Cash.Proof.left1 ℝ _ _ _ _ _ _
       (@Cash.Proof.both ℝ _ qq34 _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ qq22 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) :);
       have qq92 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq19 qq91 (@Cash.Proof.both ℝ _ _ _ qq29 qq28 _ _ _ (@Cash.Proof.cLeaf ℝ _ qq17 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ qq12 _ _ (@Eq.refl Bool true))
       (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse qq92 :)
     exact Classical.byContradiction qq93)

lemma abs_von (hs : 1 < σ) : Abs (fun q ↦ (von K q : ℂ)) σ := by
  obtain ⟨τ,hτ,hτ'⟩ := exists_between hs
  rw [← diff_lc]
  exact (abs_lc K hτ).diff hτ'

lemma deriv_logits {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (logits K) (-pitch K s) s := by
  obtain ⟨τ,hτ,hτ'⟩ := exists_between hs
  rw [pitch, ← diff_lc]
  exact (abs_lc K hτ).hasDerivAt hτ'

lemma sum_real_logits (hs : 1 < σ) :
    HasSum (fun q ↦ lc K q * exp (-σ * q.y)) (logits K σ).re ∧
      ((logits K σ).re : ℂ) = logits K σ := by
  have hσ : 1 < (σ : ℂ).re := hs
  have h : HasSum (fun q ↦ ((lc K q * exp (-σ * q.y) : ℝ) : ℂ)) (logits K σ) := by
    push_cast
    exact (abs_lc K hσ).hasSum
  have hr := Complex.hasSum_re h
  simp only [Complex.ofReal_re] at hr
  exact ⟨hr, (Complex.hasSum_ofReal.mpr hr).unique h⟩

lemma logits_anti {τ : ℝ} (hs : 1 < σ) (hle : σ ≤ τ) :
    (logits K τ).re ≤ (logits K σ).re := by
  refine hasSum_le (fun q ↦ ?_) (sum_real_logits K (hs.trans_le hle)).1 (sum_real_logits K hs).1
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by (set_option backward.isDefEq.respectTransparency false in
                                                       let qq2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                       have qq3 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre σ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 σ) qq3
                                                       have qq5 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre τ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre σ 1 Cash.Proof.eps))
                                                       have qq6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 τ) qq4 qq5
                                                       have qq7 := @Cash.Proof.certify _ qq2 Cash.Proof.Kind.ge _ _ _ qq6 hle
                                                       have qq8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq2) (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                                       have qq9 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (PP.y q) 1 Cash.Proof.eps))
                                                       have qq10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (PP.y q)) qq8 qq9
                                                       have qq11 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq10 (PP.y_pos q)
                                                       have qq12 := @Cash.Proof.epsR ℝ qq2 (Cash.Proof.pre τ 1 Cash.Proof.eps)
                                                       have qq13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (PP.y q) _ _ _ 1 qq12) rfl
                                                       have qq14 := @Cash.Proof.epsL ℝ qq2 (Cash.Proof.pre (PP.y q) 1 Cash.Proof.eps)
                                                       have qq15 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL σ _ _ _ 1 qq14) rfl
                                                       have qq16 := Cash.Proof.mulL _ _ _ _ _ _ qq13 qq15 (@Cash.Proof.aj ℝ _ _ _)
                                                       have qq17 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre τ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have qq18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 τ) qq17
                                                       have qq19 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (PP.y q) _ _ _ 1 qq12) rfl
                                                       have qq20 := Cash.Proof.normMul _ _ _ _ _ qq18 (@Cash.Proof.normAtom ℝ qq2 (PP.y q)) qq19
                                                       have qq21 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre σ 1 (Cash.Proof.pre (PP.y q) 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have qq22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ qq4 (@Cash.Proof.normAtom ℝ qq2 (PP.y q)) qq15) qq21
                                                       have qq23 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (PP.y q) 1 (Cash.Proof.pre τ 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre σ 1
                                                         (Cash.Proof.pre (PP.y q) 1 Cash.Proof.eps)))
                                                       have qq26 := fun (qq1 : ¬-τ * PP.y q ≤ -σ * PP.y q) => have qq24 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq20 qq22 qq23)
                                                         (Cash.Proof.negLE _ _ _ qq1) :); have qq25 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq7 qq11 qq16) qq24 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                         (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) qq21 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)) :); (Cash.Proof.hfalse qq25 :)
                                                       exact Classical.byContradiction qq26))) (lc_nonneg K q)

private def weight (σ : ℝ) (p : Nat.Primes) := exp (-σ * (ffac K p * logp p))

private lemma weight_lt (hs : 1 < σ) (p : Nat.Primes) : weight K σ p < 1 :=
  exp_lt_one_iff.mpr (by (set_option backward.isDefEq.respectTransparency false in
                          rename_i qi1 qi2 qi3
                          let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                          have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre σ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 σ) q3
                          have q5 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (logp p) 1 Cash.Proof.eps)
                          have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast (ffac K p)) _ _ _ 1 q5) rfl
                          have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast (ffac K p))) (@Cash.Proof.normAtom ℝ q2 (logp p)) q6
                          have q8 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Nat.cast (ffac K p)) 1 (Cash.Proof.pre (logp p) 1 Cash.Proof.eps))
                          have q9 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL σ _ _ _ 1 q8) (@Eq.refl Bool true)
                          have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q11 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q4 q7 q9) q10 (@Cash.Proof.azr ℝ _ _)
                          have q13 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q13
                          have q15 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre σ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                          have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 σ) q14 q15
                          have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 hs
                          have q18 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre σ 1 Cash.Proof.eps))
                          have q19 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q17 (Cash.Proof.right0 _ _ _ _ _ q13 q18)
                          have q20 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                          have q21 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q2) (@Cash.Proof.normOne ℝ q2) q20
                          have q22 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q21 q13
                          have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast (ffac K p))) q22 (@Cash.Proof.ajs ℝ _ _ _)
                          have q24 := @Cash.Proof.sendGap ℝ q2 ℕ (Cash.embeddingNat ℝ) 0 (ffac K p) rfl (@ffac_pos _ _ qi2 qi3 p)
                          have q25 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q23 q24) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q13 (@Cash.Proof.azl ℝ _ _))
                          have q26 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (logp p) 1 Cash.Proof.eps))
                          have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (logp p)) q10 q26
                          have q28 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q27 (logp_pos p)
                          have q29 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q25 q28 q6
                          have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL σ _ _ _ 1 q8) rfl
                          have q31 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q19 q29 q30
                          have q33 := fun (q1 : ¬-σ * (Nat.cast (ffac K p) * logp p) < 0) => have q12 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 (@Cash.Proof.negLT ℝ _ _ _ q1) :);
                            have q32 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q12 q31 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) :); (Cash.Proof.hfalse q32 :)
                          exact Classical.byContradiction q33))

private lemma atom_logits (hs : 1 < σ) (p : Nat.Primes) :
    HasSum (fun n : ℕ+ ↦ lc K (p,n) * exp (-σ * PP.y (p,n)))
      (gfac K p * -log (1-weight K σ p)) := by
  have hf := ffac_pos K p
  let i (n : ℕ) : ℕ+ := ⟨ffac K p * (n+1), by positivity⟩
  have hi : Function.Injective i := by
    intro n m h
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hf (congrArg Subtype.val h))
  simp only [lc, coeff, PP.y, PP.p, PP.k]
  apply (hi.hasSum_iff (fun x hx ↦ ?_)).mp
  · have hlt : |weight K σ p| < 1 := by
      rw [weight, abs_of_pos (exp_pos _)]
      exact weight_lt K hs p
    refine ((hasSum_pow_div_log_of_abs_lt_one hlt).mul_left _).congr_fun fun n ↦ ?_
    simp only [Function.comp_apply]
    simp [i, weight, ← exp_nat_mul]
    field_simp
  · rw [if_neg, zero_div, zero_mul]
    rintro ⟨(_|n), h⟩
    · simp at h
    · exact hx ⟨n, Subtype.ext h.symm⟩

private lemma pr_logits (hs : 1 < σ) :
    HasSum (fun i : Pr K ↦ -log (1-weight K σ i.1)) (logits K σ).re := by
  have := finite_over K
  have h : HasSum (fun p ↦ ∑' _ : Over K p, -log (1-weight K σ p)) (logits K σ).re := by
    refine (sum_real_logits K hs).1.prod_fiberwise fun p ↦ ?_
    rw [tsum_const, nsmul_eq_mul, Nat.card_coe_set_eq]
    exact atom_logits K hs p
  have hsum : Summable (fun i : Pr K ↦ -log (1-weight K σ i.1)) := by
    refine (summable_sigma_of_nonneg (fun i ↦ ?_)).mpr
      ⟨fun _ ↦ summable_of_hasFiniteSupport (Set.toFinite _), h.summable⟩
    exact neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr (weight_lt K hs i.1).le)
      (sub_le_self _ (exp_pos _).le))
  rw [← h.tsum_eq, ← hsum.tsum_sigma]
  exact hsum.hasSum

attribute [local instance] iiCancel

lemma moment_form (hs : 1 < σ) :
    moment K σ = ENNReal.ofReal (infFactor K σ * exp (logits K σ).re) := by
  have hs' := lt_trans zero_lt_one hs
  rw [moment_mellin K hs', ENNReal.ofReal_mul (infFactor_pos K hs').le]
  have nz (i : II K) : (Ideal.absNorm i.val : ℝ) ≠ 0 := by
    rw [Ne, Nat.cast_eq_zero, Ideal.absNorm_eq_zero_iff]
    exact mem_nonZeroDivisors_iff_ne_zero.mp i.property
  let χ : II K →* ℝ≥0∞ := {
    toFun i := ep (-σ * log (Ideal.absNorm i.val))
    map_one' := by simp [ep]
    map_mul' i j := by
      rw [Submonoid.coe_mul, map_mul, Nat.cast_mul, log_mul (nz i) (nz j), mul_add, ep_add]
  }
  congr 1
  apply ((factorization K).euler χ).unique
  have h := (pr_logits K hs).rexp
  unfold HasProd at *
  refine ((ENNReal.continuous_ofReal.tendsto _).comp h).congr' ?_
  filter_upwards with s
  dsimp only [Function.comp_apply]
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (exp_pos _).le)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hw : χ ((factorization K).g i) = ENNReal.ofReal (weight K σ i.1) := by
    change ep (-σ * log (Ideal.absNorm i.2.val)) = _
    rw [norm_over K, Nat.cast_pow, log_pow]
    rfl
  have hl := weight_lt K hs i.1
  have hp : 0 ≤ weight K σ i.1 := (exp_pos _).le
  have hg := hasSum_geometric_of_lt_one hp hl
  rw [exp_neg, exp_log (sub_pos.mpr hl), ← hg.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ pow_nonneg hp _) hg.summable]
  simp_rw [hw, ENNReal.ofReal_pow hp]

end OAI.NumberTheory.RankCircuits.Zeta
