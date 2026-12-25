-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.RSumMore
public import OAI.NumberTheory.RankCircuits.NSA.MeasureOps
public import OAI.NumberTheory.RankCircuits.Tally.NSA
public import OAI.NumberTheory.RankCircuits.Cash.Field

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
open HMeasure Growth Tally

namespace Mesh

def ticks (e a b : ℝ) := Finset.Ioc ⌊a/e⌋ ⌊b/e⌋

variable {e a b : ℝ} (p : 0 < e)

include p in
theorem mem {i : ℤ} : i ∈ ticks e a b ↔ a < i*e ∧ i*e ≤ b := by
  rw [ticks,Finset.mem_Ioc,Int.floor_lt,Int.le_floor,div_lt_iff₀ p,le_div_iff₀ p]

def measure (p : 0 < e) (a b : ℝ) : FMeasure ℝ :=
  ((FMeasure.count (ticks e a b)).density (fun _ => e) (fun _ _ => p.le)).map (fun i => i*e)

theorem measure_supp {t} (ht : t ∈ (measure p a b).supp) : a < t ∧ t ≤ b := by
  contrapose! ht
  rw [FMeasure.mem_supp_iff,not_not,FMeasure.weight,measure,FMeasure.eval_map,
    FMeasure.eval_density,FMeasure.eval_count]
  exact Finset.sum_eq_zero fun i hi => by
    rw [if_neg ?_, mul_zero]
    rintro rfl
    obtain ⟨x, y⟩ := (mem p).mp hi
    exact (ht x).not_ge y

theorem measure_card_le : ((measure p a b).supp.card : ℝ) * e ≤ (measure p a b).mass := by
  simp only [measure,FMeasure.mass_map,FMeasure.mass_density,FMeasure.eval_count,
    Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ p.le
  norm_cast
  refine le_trans (Finset.card_le_card (t := (ticks e a b).image (fun i : ℤ => i*e)) ?_)
    Finset.card_image_le
  intro t ht
  contrapose! ht
  rw [FMeasure.mem_supp_iff,not_not,FMeasure.weight,FMeasure.eval_map,
    FMeasure.eval_density,FMeasure.eval_count]
  exact Finset.sum_eq_zero fun i hi => by
    rw [if_neg (fun h => ht (Finset.mem_image.mpr ⟨i,hi,Eq.symm h⟩)),mul_zero]

theorem floor_bounds (p : 0 < e) (x : ℝ) :
    (⌊x/e⌋ : ℝ)*e ≤ x ∧ x < ((⌊x/e⌋ : ℝ)+1)*e :=
  ⟨(le_div_iff₀ p).mp (Int.floor_le _), (div_lt_iff₀ p).mp (Int.lt_floor_add_one _)⟩

theorem measure_mass :
    |(measure p a b).mass - max (b-a) 0| ≤ e := by
  simp only [measure,FMeasure.mass_map,FMeasure.mass_density,FMeasure.eval_count,
    Finset.sum_const,nsmul_eq_mul,ticks,Int.card_Ioc]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := ⌊b / e⌋
   let q3 := ⌊a / e⌋
   let q4 := max (b - a) 0
   let q5 := Nat.cast (Int.toNat (q2 - q3)) * e - q4
   let q6 := |q5|
   let q8 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q9 : ℝ := Int.cast (q2 - q3)
   let q10 := max q9 0
   let q11 := Cash.Proof.pre q10 1 Cash.Proof.eps
   let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
   have q14 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 a) q14
   let q16 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)
   let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)
   have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 b) q15 (@Cash.Proof.aj ℝ q8 q16 q17)
   let q19 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q20 := @Cash.Proof.cLeaf ℝ q8 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q4) q20
   let q22 := Cash.Proof.leaf ⟨0, 1, 0⟩ q19
   let q23 := Cash.Proof.node q22 q17
   have q24 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q17 q22) (@Cash.Proof.aj ℝ q8 q16 q23)
   have q26 := fun (q13 : max (b - a) 0 = b - a) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q18 q21 q24) q13
   have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q21 (@Cash.Proof.azl ℝ q8 q22)
   have q30 := fun (q27 : max (b - a) 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q28 q27
   have q31 := And.right (And.right (@Cash.Rules.max_rule ℝ q8 (b - a) 0))
   have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   let q34 := Cash.Proof.pre e 1 Cash.Proof.eps
   let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ q34
   have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 e) q33 (@Cash.Proof.azr ℝ q8 q35)
   have q37 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q36 p
   let q38 : ℝ := Int.cast q3
   let q39 := Cash.Proof.pre q38 1 Cash.Proof.eps
   have q40 := @Cash.Proof.cLeaf ℝ q8 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q41 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q38) q40
   let q42 : ℝ := Cash.Proof.pre (Int.cast q2) 1 Cash.Proof.eps
   have q43 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q42) (Cash.Proof.leaf ⟨0, 1, 0⟩ q39)
   have q44 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (Int.cast q2)) q41 q43
   have q45 := @Cash.Proof.cLeaf ℝ q8 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q46 := @Cash.Proof.cLeaf ℝ q8 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q47 := Cash.Proof.both _ _ _ _ _ _ _ q45 q46 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q48 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.castIntSub ℝ q8 q2 q3) q44) q47
   have q49 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q10) q48 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q50 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q49 (And.left (@Cash.Rules.max_rule ℝ q8 q9 0))
   have q51 := Cash.Proof.preL e _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q11)
   have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
   have q53 := Cash.Proof.preL e _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q42)
   have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q53 rfl
   let q55 := Cash.Proof.pre e 1 q11
   let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
   let q57 := Cash.Proof.pre e 1 q42
   let q58 := Cash.Proof.leaf ⟨0, 1, 0⟩ q57
   have q59 := Cash.Proof.mulR _ _ _ _ _ _ q52 q54 (@Cash.Proof.aj ℝ q8 q56 q58)
   have q60 := Cash.Proof.preL e _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q39)
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
   let q62 := Cash.Proof.pre e 1 q39
   let q63 := Cash.Proof.leaf ⟨1, 0, 0⟩ q62
   have q64 := @Cash.Proof.ajs ℝ q8 q63 (Cash.Proof.node q56 q58)
   have q65 := Cash.Proof.hmul _ _ _ _ _ q37 q50 (Cash.Proof.mulR _ _ _ _ _ _ q61 q59 q64)
   have q66 := @Cash.Proof.cLeaf ℝ q8 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q67 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 e) q66
   have q68 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q6) q67 (@Cash.Proof.aj ℝ _ _ _)
   have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q34) rfl
   have q71 := Cash.Proof.preR e _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q42)
   have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 rfl
   let q73 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
   have q74 := Cash.Proof.mulL _ _ _ _ _ _ q70 q72 (@Cash.Proof.ajs ℝ q8 q35 q73)
   have q75 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (Int.cast q2)) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q8 e) q74
   have q76 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q77 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 b) q76
   have q78 := Cash.Proof.normSub _ _ _ _ _ q75 q77 (@Cash.Proof.left0 ℝ _ q73 q35 _ _ _ (@Cash.Proof.ajs ℝ _ q73 _) (@Cash.Proof.aj ℝ _ _ q35))
   have q79 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q78 (And.right (floor_bounds p b))
   let q81 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)
   have q82 := @Cash.Proof.cLeaf ℝ q8 q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q83 := Cash.Proof.pre q6 1 Cash.Proof.eps
   let q84 := Cash.Proof.leaf ⟨1, 0, 0⟩ q83
   have q85 := Cash.Proof.right1 _ _ _ _ _ q82 (@Cash.Proof.azr ℝ q8 q84)
   let q86 := Cash.Proof.node q81 q56
   have q87 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q56 q81) q85 (@Cash.Proof.aj ℝ q8 q86 q84)
   have q88 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q86 q84) q63
   let q91 := |q5|
   have q92 := Cash.Proof.preR e _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q11)
   have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q92 rfl
   have q94 := Eq.trans (@Cash.Rules.castIntToNat ℝ _ _) (@Cash.Proof.normAtom ℝ q8 q10)
   have q95 := Cash.Proof.normMul _ _ _ _ _ q94 (@Cash.Proof.normAtom ℝ q8 e) q93
   have q96 := Cash.Proof.normSub _ _ _ _ _ q95 q21 (@Cash.Proof.aj ℝ q8 q56 q22)
   have q97 := @Cash.Proof.cLeaf ℝ q8 q83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q98 := Cash.Proof.leaf ⟨0, 1, 0⟩ q83
   have q99 := @Cash.Proof.normNeg ℝ _ q6 q84 q98 (@Cash.Proof.normAtom ℝ q8 q6) q97
   let q100 := Cash.Proof.node q56 q98
   have q101 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q56 q98) (@Cash.Proof.aj ℝ q8 q100 q22)
   have q103 := fun (q90 : q91 = q5) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q96 q99 q101) q90
   have q105 := @Cash.Proof.cLeaf ℝ q8 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q106 := @Cash.Proof.cLeaf ℝ q8 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q107 := Cash.Proof.leaf ⟨0, 1, 0⟩ q55
   let q108 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
   have q109 := @Cash.Proof.both ℝ _ q56 q22 q107 q108 Cash.Proof.z Cash.Proof.z Cash.Proof.z q105 q106 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q110 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q107 q98) q108
   have q111 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q107 q98) q110
   have q112 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q96 q109) q99 q111
   have q114 := fun (q104 : q91 = -q5) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q112 q104
   have q115 := And.right (And.right (@Cash.Rules.abs_rule ℝ q8 q5))
   let q117 := Cash.Proof.node q100 q22
   have q118 := And.left (And.right (@Cash.Rules.max_rule ℝ q8 q9 0))
   have q119 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q10 _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q10) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) q118
   have q120 := @Cash.Proof.cLeaf ℝ q8 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q122 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q55) (@Eq.refl Bool true)
   have q125 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q4) q33 (@Cash.Proof.azr ℝ q8 q108)
   have q126 := And.left (And.right (@Cash.Rules.max_rule ℝ q8 (b - a) 0))
   have q127 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q125 q126
   have q128 := Cash.Proof.preR e _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q39)
   have q129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q128 rfl
   have q130 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q39) q35 q35 q63 (Cash.Proof.node q63 q35) q70 q129 (@Cash.Proof.ajs ℝ q8 q35 q63)
   have q131 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ q38 _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q38) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q8 e) q130
   have q132 := Cash.Proof.normSub _ _ _ _ _ q131 q15 (@Cash.Proof.left1 ℝ _ q63 q35 q17 _ _ (@Cash.Proof.aj ℝ _ q35 q17) (@Cash.Proof.aj ℝ _ q63 _))
   have q133 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q132 (And.right (floor_bounds p a))
   have q134 := @Cash.Proof.cLeaf ℝ q8 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q135 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q38) (@Cash.Proof.normAtom ℝ q8 e) q129
   let q136 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)
   let q137 := Cash.Proof.leaf ⟨0, 1, 0⟩ q62
   have q138 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 a) (Cash.Proof.normNeg _ _ _ q135 q134) (@Cash.Proof.ajs ℝ q8 q136 q137)
   have q139 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q138 (And.left (floor_bounds p a))
   have q140 := Cash.Proof.hadd _ _ _ _ _ q133 q139 (@Cash.Proof.both ℝ _ q63 _ q137 q136 _ q35 q35 q134 (@Cash.Proof.left1 ℝ _ q35 q17 q136 _ q35 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ q8 q35))
     (@Cash.Proof.azl ℝ _ q35))
   have q141 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q127 q140 (@Cash.Proof.aj ℝ q8 q108 q35)
   have q147 := Cash.Proof.left1 _ _ _ _ _ q105 (@Cash.Proof.azr ℝ q8 q81)
   have q148 := Cash.Proof.both _ _ _ _ _ _ _ q147 q97 (@Cash.Proof.azr ℝ q8 q81)
   have q149 := Cash.Proof.right0 _ _ _ _ _ q134 (@Cash.Proof.azl ℝ q8 q136)
   have q150 := @Cash.Proof.right1 ℝ _ q108 (Cash.Proof.node q137 q136) q63 q136 (Cash.Proof.node q108 q136) q149 (@Cash.Proof.aj ℝ q8 q108 q136)
   have q151 := @Cash.Proof.aj ℝ q8 q81 (Cash.Proof.node q108 q136)
   let q159 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
   have q162 := fun (q160 : q10 = q9) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ q9 q10 _ q12 _ (Eq.trans (@Cash.Rules.castIntSub ℝ q8 q2 q3) q44) (@Cash.Proof.normNeg ℝ _ q10 q159 q12
     (@Cash.Proof.normAtom ℝ q8 q10) q120) (@Cash.Proof.left1 ℝ _ _ _ q12 _ _ (@Cash.Proof.ajs ℝ _ _ q12) (@Cash.Proof.aj ℝ _ _ _))) q160
   have q164 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q10) q120
   have q165 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q164 (@Cash.Proof.azl ℝ q8 q12)
   have q167 := fun (q163 : q10 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q165 q163
   have q168 := And.right (And.right (@Cash.Rules.max_rule ℝ q8 q9 0))
   have q170 := @Cash.Proof.cLeaf ℝ q8 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q173 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q39) rfl
   have q174 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q11) rfl
   have q175 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q42) rfl
   have q176 := Cash.Proof.mulL _ _ _ _ _ _ q174 q175 (@Cash.Proof.aj ℝ _ q159 _)
   have q177 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q39) (Cash.Proof.node q159 (Cash.Proof.leaf ⟨0, 1, 0⟩ q42))
   have q179 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q71 rfl
   have q180 := @Cash.Proof.mulL ℝ _ q159 (Cash.Proof.leaf ⟨0, 1, 0⟩ q42) q35 q56 q58 (Cash.Proof.node q56 q58) q93 q179 (@Cash.Proof.aj ℝ q8 q56 q58)
   have q183 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q62) (@Eq.refl Bool true)
   have q184 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q57) (@Eq.refl Bool true)
   have q185 := @Cash.Proof.mulL ℝ _ q56 q58 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q107 q73 (Cash.Proof.node q107 q73) q122 q184 (@Cash.Proof.aj ℝ q8 q107 q73)
   have q186 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q107 q73) q137
   have q188 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q189 := Cash.Proof.both _ _ _ _ _ _ _ q76 q188 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q190 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q108 q136) q151
   have q191 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q4) (Cash.Proof.normNeg _ _ _ q18 q189) q190
   have q192 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q191 (And.left (@Cash.Rules.max_rule ℝ q8 (b - a) 0))
   have q193 := @Cash.Proof.cLeaf ℝ q8 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q194 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (Int.cast q2)) (@Cash.Proof.normAtom ℝ q8 e) q72
   let q195 := Cash.Proof.node q16 q58
   have q196 := @Cash.Proof.normSub ℝ _ b (Int.cast q2 * e) q16 q58 q195 (@Cash.Proof.normAtom ℝ q8 b) (Cash.Proof.normNeg _ _ _ q194 q193) (@Cash.Proof.aj ℝ q8 q16 q58)
   have q197 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q196 (And.left (floor_bounds p b))
   have q198 := Cash.Proof.hadd _ _ _ _ _ q192 q197 (@Cash.Proof.left0 ℝ _ q81 _ q195 q58 _ (@Cash.Proof.right0 ℝ _ q16 q58 q81 _ q58 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q58)) (@Cash.Proof.aj ℝ _ q58 _))
   have q201 := @Cash.Proof.cLeaf ℝ q8 q62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q202 := @Cash.Proof.cLeaf ℝ q8 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q203 := Cash.Proof.both _ _ _ _ _ _ _ q202 q14 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   let q204 := Cash.Proof.leaf ⟨0, 1, 0⟩ q34
   have q205 := @Cash.Proof.both ℝ _ q137 (Cash.Proof.node q204 q136) q63 (Cash.Proof.node q35 q17) Cash.Proof.z Cash.Proof.z Cash.Proof.z q201 q203 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q206 := Cash.Proof.left1 _ _ _ _ _ q205 (@Cash.Proof.azr ℝ q8 q108)
   have q207 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q107 q84) q108
   have q213 := Cash.Proof.preL q38 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q11)
   have q214 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL e _ _ _ 1 q213) (@Eq.refl Bool true)
   have q215 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q11)
   have q216 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q215 rfl
   let q217 := Cash.Proof.pre a 1 q11
   let q218 := Cash.Proof.leaf ⟨0, 1, 0⟩ q217
   have q219 := Cash.Proof.mulL _ _ _ _ _ _ q52 q216 (@Cash.Proof.ajs ℝ q8 q56 q218)
   let q220 := Cash.Proof.pre e 1 (Cash.Proof.pre q38 1 q11)
   let q221 := Cash.Proof.leaf ⟨1, 0, 0⟩ q220
   have q222 := @Cash.Proof.ajs ℝ q8 q221 (Cash.Proof.node q218 q56)
   have q224 := @Cash.Proof.cLeaf ℝ q8 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q225 := @Cash.Proof.right1 ℝ _ q218 q56 q107 Cash.Proof.z q218 q224 (@Cash.Proof.azr ℝ q8 q218)
   let q226 := Cash.Proof.node q221 q98
   have q227 := Cash.Proof.both _ _ _ _ _ _ _ q225 (@Cash.Proof.ajs ℝ q8 q98 q221) (@Cash.Proof.aj ℝ q8 q218 q226)
   have q228 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q218 q226) q108
   have q230 := @Cash.Proof.cLeaf ℝ q8 q83 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q231 := @Cash.Proof.left1 ℝ _ q221 q98 q84 Cash.Proof.z q221 q230 (@Cash.Proof.azr ℝ q8 q221)
   have q232 := @Cash.Proof.left1 ℝ _ q218 q226 q84 q221 (Cash.Proof.node q218 q221) q231 (@Cash.Proof.aj ℝ q8 q218 q221)
   have q233 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q218 q221) (Cash.Proof.node q108 q204)
   have q234 := Cash.Proof.both _ _ _ _ _ _ _ q232 (@Cash.Proof.aj ℝ q8 q108 q204) q233
   have q236 := Cash.Proof.preR q38 _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q11)
   have q237 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR e _ _ _ 1 q236) (@Eq.refl Bool true)
   have q238 := Cash.Proof.preR a _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q11)
   have q239 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q238 rfl
   have q240 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q220) (Cash.Proof.leaf ⟨1, 0, 0⟩ q217)
   have q241 := Cash.Proof.hmul _ _ _ _ _ q119 q139 (Cash.Proof.mulR _ _ _ _ _ _ q237 q239 q240)
   have q242 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q133 q241 (@Cash.Proof.ajs ℝ _ _ _)
   have q243 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q139 q242 (@Cash.Proof.right1 ℝ _ _ _ _ q35 _ (@Cash.Proof.both ℝ _ q137 q136 q63 _ _ q35 q35 q201 (@Cash.Proof.right1 ℝ _ q35 q17 q136 _ q35 q14 (@Cash.Proof.azr ℝ q8 q35))
     (@Cash.Proof.azl ℝ _ q35)) (@Cash.Proof.aj ℝ _ _ q35))
   have q249 := Cash.Proof.right1 _ _ _ _ _ q105 (@Cash.Proof.azr ℝ q8 q16)
   have q250 := Cash.Proof.left0 _ _ _ _ _ q249 (@Cash.Proof.aj ℝ q8 q16 q58)
   let q251 := Cash.Proof.node q204 q17
   have q252 := @Cash.Proof.aj ℝ q8 q195 (Cash.Proof.node q63 q251)
   have q253 := Cash.Proof.both _ _ _ _ _ _ _ q250 (@Cash.Proof.aj ℝ q8 q63 q251) q252
   have q255 := Cash.Proof.left1 _ _ _ _ _ q188 (@Cash.Proof.azr ℝ q8 q204)
   have q256 := Cash.Proof.both _ _ _ _ _ _ _ q134 q255 (@Cash.Proof.azl ℝ q8 q204)
   have q257 := @Cash.Proof.left1 ℝ _ q195 (Cash.Proof.node q63 q251) (Cash.Proof.node q137 q136) q204 (Cash.Proof.node q195 q204) q256 (@Cash.Proof.aj ℝ q8 q195 q204)
   have q262 := fun (q1 : ¬q6 ≤ e) => have q69 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q68 (Cash.Proof.negLE _ _ _ q1) :); have q80 := (Cash.Proof.hadd _ _ _ _ _ q69 q79 (@Cash.Proof.both ℝ _ _ _ _ q35 _ _ _
     (@Cash.Proof.right1 ℝ _ _ q73 _ _ _ (@Cash.Proof.aj ℝ _ _ q73) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.cLeaf ℝ _ q34 _ _ rfl) (@Cash.Proof.azr ℝ _ _)) :); have q89 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q65 q80
     (Cash.Proof.left0 _ _ _ _ _ q87 q88) :); have q157 := (fun (q7 : Cash.Proof.Holds Cash.Proof.Kind.ge q12) => have q121 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q119 q7 q120) q93 :); have q123 := (@Cash.Proof.heqMul ℝ _ q56
     (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q107 q121 q122 :); have q124 := (Cash.Proof.hadd _ _ _ _ _ q123 q69 (@Cash.Proof.right0 ℝ _ q84 _ q107 _ _ (@Cash.Proof.aj ℝ _ q107 q84) (@Cash.Proof.aj ℝ _ _ _)) :);
     have q142 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q124 q141 (@Cash.Proof.left1 ℝ _ _ _ _ q108 _ (@Cash.Proof.right1 ℝ _ q108 q35 _ _ q108 (@Cash.Proof.cLeaf ℝ _ q34 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azr ℝ q8 q108)) (@Cash.Proof.aj ℝ _ _ q108)) :); have q144 := (fun (q116 : Cash.Proof.Holds Cash.Proof.Kind.eq q117) => have q143 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q116 q142
     (@Cash.Proof.both ℝ _ q100 q22 _ q108 _ _ _ (@Cash.Proof.both ℝ _ q56 q98 q107 q84 _ _ _ q105 (@Cash.Proof.cLeaf ℝ _ q83 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) q106 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) :);
     (Cash.Proof.hfalse q143 :) :); have q145 := (Or.resolve_left (Or.imp q103 q114 (And.right q115)) q144 :); have q146 := (Cash.Proof.hadd _ _ _ _ _ q145 q139 (@Cash.Proof.left1 ℝ _ _ q108 _ _ _ (@Cash.Proof.aj ℝ _ q108 _)
     (@Cash.Proof.aj ℝ _ _ _)) :); have q152 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q89 q146 (Cash.Proof.both _ _ _ _ _ _ _ q148 q150 q151) :); have q154 := (fun (q32 : Cash.Proof.Holds Cash.Proof.Kind.eq
     (Cash.Proof.node q16 q23)) => have q153 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q32 q152 (@Cash.Proof.both ℝ _ q16 q23 q81 _ _ _ _ q76 (@Cash.Proof.both ℝ _ q22 q17 q108 q136 _ _ _ q106 (@Cash.Proof.cLeaf ℝ _ _ _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q153 :) :); have q155 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _
     (@Cash.Proof.hadd ℝ _ _ _ q56 _ _ q121 q69 (@Cash.Proof.right0 ℝ _ q84 _ q56 _ _ (@Cash.Proof.aj ℝ _ q56 q84) (@Cash.Proof.aj ℝ _ _ _))) (@Cash.Proof.hadd ℝ _ _ _ _ q35 _ q145 q140 (@Cash.Proof.left1 ℝ _ _ q108 q35 _ _
     (@Cash.Proof.aj ℝ q8 q108 q35) (@Cash.Proof.aj ℝ _ _ _))) (@Cash.Proof.both ℝ _ _ _ _ _ _ q108 q108 (@Cash.Proof.both ℝ _ q56 q84 q107 q98 _ _ _ q105 q97 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.right1 ℝ _ q108 q35 _ _ q108
     (@Cash.Proof.cLeaf ℝ _ q34 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ q8 q108)) (@Cash.Proof.azl ℝ _ q108)) :); have q156 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Or.resolve_left (Or.imp q26 q30 q31) q154) q155 q106 :);
     (Cash.Proof.hfalse q156 :) :); have q199 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q198 q69 (@Cash.Proof.both ℝ _ q58 _ q84 _ _ _ _ (@Cash.Proof.ajs ℝ _ q58 q84) (@Cash.Proof.left1 ℝ _ q108 q136 _ _ _ (@Cash.Proof.ajs ℝ _ q136 _)
     (@Cash.Proof.aj ℝ _ q108 _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q260 := (fun (q158 : Cash.Proof.Holds Cash.Proof.Kind.gt q159) => have q172 := (fun (q169 : Cash.Proof.Holds Cash.Proof.Kind.eq q12) => Cash.Proof.hfalse
     (Cash.Proof.hadd _ _ _ _ _ q169 q158 q170) :); have q178 := (Cash.Proof.heqMul _ _ _ (Or.resolve_right (Or.imp q162 q167 q168) q172) (Cash.Proof.mulL _ _ _ _ _ _ q173 q176 q177) :); have q181 := (Cash.Proof.heqMul _ _ _ q178
     (Cash.Proof.mulL _ _ _ _ _ _ q129 q180 q64) :); have q187 := (Cash.Proof.heqMul _ _ _ q181 (Cash.Proof.mulL _ _ _ _ _ _ q185 q183 q186) :); have q200 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q187 q199
     (@Cash.Proof.both ℝ _ _ q137 _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q107 q73 _ q84 _ (@Cash.Proof.right1 ℝ _ q84 q58 q73 _ q84 q193 (@Cash.Proof.azr ℝ q8 q84)) (@Cash.Proof.aj ℝ _ q107 q84)) (@Cash.Proof.right1 ℝ _ q108 _ q137 _ _
     (@Cash.Proof.aj ℝ _ q137 _) (@Cash.Proof.aj ℝ _ q108 _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q208 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q200 q133 (Cash.Proof.left1 _ _ _ _ _ q206 q207) :); have q210 := (fun
     (q182 : Cash.Proof.Holds Cash.Proof.Kind.eq q117) => have q209 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q182 q208 (@Cash.Proof.both ℝ _ q100 q22 _ q108 _ _ _ (@Cash.Proof.both ℝ _ q56 q98 q107 q84 _ _ _ q105
     (@Cash.Proof.cLeaf ℝ _ q83 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) q106 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q209 :) :); have q211 := (Or.resolve_left (Or.imp q103 q114
     (And.right q115)) q210 :); have q223 := (Cash.Proof.hmul _ _ _ _ _ q133 q158 (Cash.Proof.mulL _ _ _ _ _ _ q214 q219 q222) :); have q229 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q211 q223 (Cash.Proof.left0 _ _ _ _ _ q227 q228) :);
     have q235 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q229 q69 q234 :); have q244 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q235 q243 (@Cash.Proof.both ℝ _ _ _ _ q35 _ q108 q108
     (@Cash.Proof.both ℝ _ q218 q221 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q217 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q220 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.left1 ℝ _ q108 q204 q35 _ q108 q202
     (@Cash.Proof.azr ℝ q8 q108)) (@Cash.Proof.azl ℝ _ q108)) :); have q246 := (fun (q212 : Cash.Proof.Holds Cash.Proof.Kind.eq q22) => have q245 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q212 q244 q106 :);
     (Cash.Proof.hfalse q245 :) :); have q247 := (Cash.Proof.hadd _ _ _ _ _ q211 (Or.resolve_right (Or.imp q26 q30 q31) q246) (@Cash.Proof.both ℝ _ _ q108 q16 q23 _ q17 _ (@Cash.Proof.left0 ℝ _ q107 q98 q16 _ _
     (@Cash.Proof.ajs ℝ _ q107 q16) (@Cash.Proof.aj ℝ _ _ q98)) (@Cash.Proof.right0 ℝ _ q22 q17 q108 _ q17 q20 (@Cash.Proof.azl ℝ _ q17)) (@Cash.Proof.aj ℝ _ _ q17)) :); have q248 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q247 q69
     (@Cash.Proof.both ℝ _ _ q17 q84 q204 _ _ _ (@Cash.Proof.left1 ℝ _ _ q98 q84 _ _ q230 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.ajs ℝ _ q17 q204) (@Cash.Proof.aj ℝ _ _ _)) :);
     have q254 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q181 q248 q253 :); have q258 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q254 q139 q257 :); have q259 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q79 q258
     (@Cash.Proof.both ℝ _ _ q35 q195 q204 _ _ _ (@Cash.Proof.both ℝ _ q81 q73 q16 q58 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q193 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) q66 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) :);
     (Cash.Proof.hfalse q259 :) :); (Or.elim (@Cash.Proof.branchWeak ℝ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) q157 q260 :)
   exact Classical.byContradiction q262)

theorem measure_restrict {c d : ℝ} (h : c ≤ a) (k : b ≤ d) (f) :
    (measure p a b).eval f =
      (measure p c d).eval (fun x => if a < x ∧ x ≤ b then f x else 0) := by
  have z : (ticks e c d).filter (fun i : ℤ => a < i*e ∧ i*e ≤ b) = ticks e a b := by
    ext i
    rw [Finset.mem_filter,mem p,mem p,and_iff_right_iff_imp]
    exact fun ⟨x,y⟩ => ⟨h.trans_lt x,y.trans k⟩
  simp [measure,mul_ite,← Finset.sum_filter,z]

theorem measure_id :
    ∃ x, |x - (a+b)/2| ≤ e ∧
      (measure p a b).eval (fun t => t) = (measure p a b).mass * x := by
  let m := ⌊a/e⌋ + ⌊b/e⌋ + 1
  let x := (m : ℝ) * e / 2
  refine ⟨x, by (set_option backward.isDefEq.respectTransparency false in
                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                 let q3 := x - (a + b) / 2
                 let q4 := |q3|
                 let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                 have q7 := Eq.trans (@Cash.Rules.castIntNum ℝ q6 1) (@Cash.Proof.normNat ℝ q6 1)
                 have q8 := Eq.trans (@Cash.Rules.castIntAdd ℝ q6 (⌊a / e⌋) (⌊b / e⌋)) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.aj ℝ _ _ _))
                 let q9 : ℝ := Cash.Proof.pre (Int.cast ⌊a / e⌋) 1 Cash.Proof.eps
                 let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                 have q11 := @Cash.Proof.ajs ℝ q6 q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                 let q12 : ℝ := Cash.Proof.pre (Int.cast ⌊b / e⌋) 1 Cash.Proof.eps
                 have q13 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q10) (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)
                 have q14 := Cash.Proof.normAdd _ _ _ _ _ q8 q7 (Cash.Proof.left0 _ _ _ _ _ q11 q13)
                 let q15 := Cash.Proof.pre e 1 Cash.Proof.eps
                 have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q15) rfl
                 have q17 := Cash.Proof.preR e _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q9)
                 have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
                 let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
                 let q20 := Cash.Proof.pre e 1 q9
                 let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
                 have q22 := Cash.Proof.mulL _ _ _ _ _ _ q16 q18 (@Cash.Proof.ajs ℝ q6 q19 q21)
                 have q23 := Cash.Proof.preR e _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q12)
                 have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                 let q25 := Cash.Proof.pre e 1 q12
                 let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
                 have q27 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.node q21 q19) q26
                 have q28 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.castIntAdd ℝ _ _ _) q14) (@Cash.Proof.normAtom ℝ q6 e) (Cash.Proof.mulL _ _ _ _ _ _ q22 q24 q27)
                 have q29 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                 have q30 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q6 2) q29
                 have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q25) rfl
                 have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q20) rfl
                 have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q15) rfl
                 have q34 := Cash.Proof.mulL _ _ _ _ _ _ q32 q33 (@Cash.Proof.aj ℝ _ _ _)
                 let q35 := Cash.Proof.leaf ⟨1, 0, 1⟩ q25
                 let q36 := Cash.Proof.leaf ⟨1, 0, 1⟩ q20
                 have q37 := @Cash.Proof.aj ℝ q6 q35 (Cash.Proof.node q36 (Cash.Proof.leaf ⟨1, 0, 1⟩ q15))
                 have q38 := Cash.Proof.normMul _ _ _ _ _ q28 q30 (Cash.Proof.mulL _ _ _ _ _ _ q31 q34 q37)
                 have q39 := Eq.trans (@Cash.Rules.div_rule ℝ q6 (Int.cast m * e) 2) q38
                 let q40 := Cash.Proof.pre a 1 Cash.Proof.eps
                 let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
                 let q42 := Cash.Proof.pre b 1 Cash.Proof.eps
                 let q43 := Cash.Proof.leaf ⟨1, 0, 0⟩ q42
                 have q44 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 a) (@Cash.Proof.normAtom ℝ q6 b) (@Cash.Proof.ajs ℝ q6 q41 q43)
                 have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q42) rfl
                 have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q40) rfl
                 have q47 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 1⟩ q42) (Cash.Proof.leaf ⟨1, 0, 1⟩ q40)
                 have q48 := Cash.Proof.normMul _ _ _ _ _ q44 q30 (Cash.Proof.mulL _ _ _ _ _ _ q45 q46 q47)
                 have q49 := Eq.trans (@Cash.Rules.div_rule ℝ q6 (a + b) 2) q48
                 have q50 := @Cash.Proof.cLeaf ℝ q6 q42 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                 have q51 := @Cash.Proof.cLeaf ℝ q6 q40 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                 have q52 := Cash.Proof.both _ _ _ _ _ _ _ q50 q51 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                 have q53 := Cash.Proof.normSub _ _ _ _ _ q39 (Cash.Proof.normNeg _ _ _ q49 q52) (@Cash.Proof.both ℝ _ q35 _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ q35 _) (@Cash.Proof.left1 ℝ _ q36 _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                   (@Cash.Proof.aj ℝ _ q36 _)) (@Cash.Proof.aj ℝ _ _ _))
                 let q54 := Cash.Proof.pre q4 1 Cash.Proof.eps
                 have q55 := @Cash.Proof.cLeaf ℝ q6 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q56 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q55
                 let q57 := Cash.Proof.leaf ⟨0, 1, 0⟩ q54
                 let q58 := Cash.Proof.node q57 q35
                 have q59 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 1⟩ q42) q58
                 have q60 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q35 q57) q59
                 let q61 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q42) q58
                 let q62 := Cash.Proof.node q36 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q15) (Cash.Proof.leaf ⟨0, 1, 1⟩ q40))
                 have q63 := Cash.Proof.left0 _ _ _ _ _ q60 (@Cash.Proof.aj ℝ q6 q61 q62)
                 have q65 := fun (q5 : |q3| = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q53 q56 q63) q5
                 have q67 := @Cash.Proof.cLeaf ℝ q6 q42 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                 have q68 := @Cash.Proof.cLeaf ℝ q6 q25 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                 have q69 := Cash.Proof.both _ _ _ _ _ _ _ q67 q68 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                 have q70 := @Cash.Proof.cLeaf ℝ q6 q20 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                 have q71 := @Cash.Proof.cLeaf ℝ q6 q15 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                 have q72 := @Cash.Proof.cLeaf ℝ q6 q40 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                 have q73 := Cash.Proof.both _ _ _ _ _ _ _ q71 q72 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                 have q74 := Cash.Proof.both _ _ _ _ _ _ _ q70 q73 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                 have q75 := Cash.Proof.both _ _ _ _ _ _ _ q69 q74 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                 have q76 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q53 q75) q56 (@Cash.Proof.left0 ℝ _ _ _ q57 _ _ (@Cash.Proof.left1 ℝ _ _ _ q57 _ _ (@Cash.Proof.ajs ℝ _ _ q57) (@Cash.Proof.aj ℝ _ _ _))
                   (@Cash.Proof.aj ℝ _ _ _))
                 have q78 := fun (q66 : |q3| = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q76 q66
                 have q79 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 q3))
                 have q81 := @Cash.Proof.cLeaf ℝ q6 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q82 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ e _ q19 q26 (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ q6 e) q24) q81
                 let q83 := Cash.Proof.leaf ⟨0, 1, 0⟩ q25
                 have q84 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 b) q82 (@Cash.Proof.aj ℝ q6 q43 q83)
                 have q85 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q84 (And.left (floor_bounds p b))
                 have q86 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q42) rfl
                 have q87 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q6 q54) (@Eq.refl Bool true)
                 have q88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q25) rfl
                 let q89 := Cash.Proof.leaf ⟨0, 2, 0⟩ q54
                 have q90 := Cash.Proof.mulL _ _ _ _ _ _ q87 q88 (@Cash.Proof.aj ℝ q6 q89 q26)
                 let q91 := Cash.Proof.leaf ⟨0, 1, 0⟩ q42
                 let q92 := Cash.Proof.node q89 q26
                 have q93 := Cash.Proof.mulL _ _ _ _ _ _ q86 q90 (@Cash.Proof.aj ℝ q6 q91 q92)
                 have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q20) rfl
                 have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q15) rfl
                 have q96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q40) rfl
                 let q97 := Cash.Proof.leaf ⟨0, 1, 0⟩ q40
                 have q98 := Cash.Proof.mulL _ _ _ _ _ _ q95 q96 (@Cash.Proof.aj ℝ q6 q19 q97)
                 let q99 := Cash.Proof.node q19 q97
                 have q100 := Cash.Proof.mulL _ _ _ _ _ _ q94 q98 (@Cash.Proof.aj ℝ q6 q21 q99)
                 have q101 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q91 q92) (Cash.Proof.node q21 q99)
                 have q103 := @Cash.Proof.cLeaf ℝ q6 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q104 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 e) q103
                 have q105 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q104 (@Cash.Proof.aj ℝ _ _ _)
                 have q107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q54) rfl
                 have q108 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q6 q15) rfl
                 have q109 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ q54) (Cash.Proof.leaf ⟨0, 2, 0⟩ q15)
                 have q111 := @Cash.Proof.cLeaf ℝ q6 q54 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                 have q112 := @Cash.Proof.left0 ℝ _ q89 q26 (Cash.Proof.leaf ⟨2, 0, 0⟩ q54) Cash.Proof.z q26 q111 (@Cash.Proof.azl ℝ q6 q26)
                 have q113 := Cash.Proof.left1 _ _ _ _ _ q112 (@Cash.Proof.aj ℝ q6 q91 q26)
                 have q114 := @Cash.Proof.aLeaf ℝ q6 q15 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                 let q115 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
                 have q116 := Cash.Proof.left0 _ _ _ _ _ q114 (@Cash.Proof.aj ℝ q6 q115 q97)
                 let q117 := Cash.Proof.node q115 q97
                 have q118 := Cash.Proof.left1 _ _ _ _ _ q116 (@Cash.Proof.aj ℝ q6 q21 q117)
                 let q119 := Cash.Proof.node q91 q26
                 have q120 := @Cash.Proof.aj ℝ q6 q119 (Cash.Proof.node q21 q117)
                 have q122 := @Cash.Proof.cLeaf ℝ q6 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q123 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 a) q122
                 have q124 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normMul ℝ _ _ e _ q19 _ (@Cash.Proof.normAdd ℝ _ _ _ q10 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ _) q11) (@Cash.Proof.normAtom ℝ q6 e) q22) q123
                   (@Cash.Proof.left1 ℝ _ q21 q19 q97 q99 _ (@Cash.Proof.aj ℝ q6 q19 q97) (@Cash.Proof.aj ℝ q6 q21 q99))
                 have q125 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q124 (And.right (floor_bounds p a))
                 have q126 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Int.cast ⌊a / e⌋)) (@Cash.Proof.normAtom ℝ q6 e) q18
                 have q127 := @Cash.Proof.cLeaf ℝ q6 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 let q128 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
                 have q129 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 a) (Cash.Proof.normNeg _ _ _ q126 q127) (@Cash.Proof.ajs ℝ q6 q41 q128)
                 have q130 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q129 (And.left (floor_bounds p a))
                 have q131 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q6 q20) rfl
                 have q132 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q40) rfl
                 have q133 := Cash.Proof.mulL _ _ _ _ _ _ q131 q132 (@Cash.Proof.aj ℝ _ _ _)
                 have q134 := Cash.Proof.hmul _ _ _ _ _ q130 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q133
                 have q135 := @Cash.Proof.aLeaf ℝ q6 q20 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q136 := @Cash.Proof.aLeaf ℝ q6 q40 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                 have q137 := Cash.Proof.left1 _ _ _ _ _ q136 (@Cash.Proof.aj ℝ q6 q19 q41)
                 have q138 := @Cash.Proof.aj ℝ q6 q128 (Cash.Proof.node q19 q41)
                 have q139 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q125 q134 (Cash.Proof.both _ _ _ _ _ _ _ q135 q137 q138)
                 have q140 := @Cash.Proof.cLeaf ℝ q6 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have q141 := @Cash.Proof.cLeaf ℝ q6 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have q142 := Cash.Proof.both _ _ _ _ _ _ _ q140 q141 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                 have q143 := Cash.Proof.both _ _ _ _ _ _ _ q127 q142 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                 have q144 := Cash.Proof.left1 _ _ _ _ _ q143 (@Cash.Proof.azr ℝ q6 q119)
                 have q146 := @Cash.Proof.cLeaf ℝ q6 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q147 := @Cash.Proof.cLeaf ℝ q6 q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have q148 := Cash.Proof.both _ _ _ _ _ _ _ q146 q147 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                 have q152 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 b) q146
                 have q153 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normMul ℝ _ _ e _ q19 _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _))
                   (@Cash.Proof.normAtom ℝ q6 e) (@Cash.Proof.mulL ℝ _ _ _ q19 q19 q26 _ q16 q24 (@Cash.Proof.ajs ℝ _ q19 q26))) q152 (@Cash.Proof.left0 ℝ _ q26 q19 q91 q119 _ (@Cash.Proof.ajs ℝ _ q26 q91) (@Cash.Proof.aj ℝ _ q119 q19))
                 have q154 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q153 (And.right (floor_bounds p b))
                 have q155 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q42) rfl
                 have q156 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q25) rfl
                 have q157 := Cash.Proof.mulL _ _ _ _ _ _ q87 q156 (@Cash.Proof.aj ℝ q6 q89 q83)
                 let q158 := Cash.Proof.node q89 q83
                 have q159 := Cash.Proof.mulL _ _ _ _ _ _ q155 q157 (@Cash.Proof.aj ℝ q6 q43 q158)
                 have q160 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q20) rfl
                 have q161 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q15) rfl
                 have q162 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q40) rfl
                 have q163 := Cash.Proof.mulL _ _ _ _ _ _ q161 q162 (@Cash.Proof.aj ℝ q6 q115 q41)
                 let q164 := Cash.Proof.node q115 q41
                 have q165 := Cash.Proof.mulL _ _ _ _ _ _ q160 q163 (@Cash.Proof.aj ℝ q6 q128 q164)
                 have q166 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q43 q158) (Cash.Proof.node q128 q164)
                 have q168 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.left0 ℝ _ q89 q83 _ _ q83 q111 (@Cash.Proof.azl ℝ _ q83)) (@Cash.Proof.aj ℝ q6 q43 q83)
                 have q169 := @Cash.Proof.aLeaf ℝ q6 q15 (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨0, 3, 0⟩) rfl
                 have q170 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 3, 0⟩ q15) q41
                 let q171 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 3, 0⟩ q15) q41
                 have q172 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q169 q170) (@Cash.Proof.aj ℝ q6 q128 q171)
                 let q173 := Cash.Proof.node q43 q83
                 have q174 := @Cash.Proof.aj ℝ q6 q173 (Cash.Proof.node q128 q171)
                 have q176 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q20) rfl
                 have q177 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q15) rfl
                 have q178 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q6 q40) rfl
                 let q179 := Cash.Proof.leaf ⟨2, 0, 0⟩ q15
                 have q180 := @Cash.Proof.aj ℝ q6 q179 (Cash.Proof.leaf ⟨0, 2, 0⟩ q40)
                 have q181 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ q20) (Cash.Proof.node q179 (Cash.Proof.leaf ⟨0, 2, 0⟩ q40))
                 have q182 := Cash.Proof.mulL _ _ _ _ _ _ q176 (Cash.Proof.mulL _ _ _ _ _ _ q177 q178 q180) q181
                 have q183 := Cash.Proof.hmul _ _ _ _ _ q125 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q182
                 have q184 := @Cash.Proof.aLeaf ℝ q6 q20 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have q185 := @Cash.Proof.aLeaf ℝ q6 q40 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q186 := Cash.Proof.left1 _ _ _ _ _ q185 (@Cash.Proof.aj ℝ q6 q179 q97)
                 have q187 := @Cash.Proof.aj ℝ q6 q21 (Cash.Proof.node q179 q97)
                 have q188 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q183 q130 (Cash.Proof.both _ _ _ _ _ _ _ q184 q186 q187)
                 have q189 := @Cash.Proof.cLeaf ℝ q6 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have q190 := @Cash.Proof.aLeaf ℝ q6 q15 (⟨0, 3, 0⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q191 := Cash.Proof.both _ _ _ _ _ _ _ q190 q122 (@Cash.Proof.azr ℝ q6 q115)
                 have q192 := Cash.Proof.both _ _ _ _ _ _ _ q189 q191 (@Cash.Proof.azl ℝ q6 q115)
                 have q193 := Cash.Proof.left1 _ _ _ _ _ q192 (@Cash.Proof.aj ℝ q6 q173 q115)
                 have q195 := @Cash.Proof.cLeaf ℝ q6 q42 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have q196 := Cash.Proof.both _ _ _ _ _ _ _ q195 q81 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                 have q197 := Cash.Proof.both _ _ _ _ _ _ _ q196 q103 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                 have q201 := fun (q1 : ¬q4 ≤ e) => have q106 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q105 (Cash.Proof.negLE _ _ _ q1) :); have q110 := (Cash.Proof.hmul _ _ _ _ _ q106 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl)
                   (Cash.Proof.mulL _ _ _ _ _ _ q107 q108 q109) :); have q150 := (fun (q80 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q61 q62)) => have q102 := (Cash.Proof.heqMul _ _ _ q80
                   (Cash.Proof.mulL _ _ _ _ _ _ q93 q100 q101) :); have q121 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q102 q110 (Cash.Proof.both _ _ _ _ _ _ _ q113 q118 q120) :);
                   have q145 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q121 q139 q144 :); have q149 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q85 q145 q148 :); (Cash.Proof.hfalse q149 :) :); have q199 := (fun
                   (q151 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q42) (Cash.Proof.node q57 (Cash.Proof.leaf ⟨0, 1, 1⟩ q25))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q20)
                   (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q15) (Cash.Proof.leaf ⟨1, 0, 1⟩ q40))))) => have q167 := (Cash.Proof.heqMul _ _ _ q151 (Cash.Proof.mulL _ _ _ _ _ _ q159 q165 q166) :);
                   have q175 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q167 q110 (Cash.Proof.both _ _ _ _ _ _ _ q168 q172 q174) :); have q194 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q175 q188 q193 :);
                   have q198 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q154 q194 q197 :); (Cash.Proof.hfalse q198 :) :); (Or.elim (Or.imp q65 q78 (And.right q79)) q150 q199 :)
                 exact Classical.byContradiction q201), ?_⟩
  rw [← FMeasure.eval_const]
  simp only [measure,FMeasure.eval_map,FMeasure.eval_density,FMeasure.eval_count]
  have k : ∀ i ∈ ticks e a b, m - i ∈ ticks e a b := by
    simp only [ticks,Finset.mem_Ioc]
    intros; omega
  have h : ∑ i ∈ ticks e a b, e * (i * e) =
      ∑ i ∈ ticks e a b, e * ((↑(m-i) : ℝ) * e) :=
    Finset.sum_nbij' (m - ·) (m - ·) k k (by simp) (by simp) (by simp)
  have z : (∑ i ∈ ticks e a b, e * (i * e)) + (∑ i ∈ ticks e a b, e * ((↑(m-i) : ℝ) * e)) =
      2 * (∑ _ ∈ ticks e a b, e*x) := by
    (suffices q0 : ∀ (i : ℤ), @Eq ℝ (@HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ (@Distrib.toAdd ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (e * (Int.cast i * e)) (e * (Int.cast (m - i) * e))) (@HMul.hMul ℝ ℝ ℝ
       (@instHMul ℝ (@Distrib.toMul ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) 2 (e * x)) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @Sums.self ℝ Real.instField ℤ (Finset.sum (ticks e a b)) (sumSummator (ticks e a b)) (fun i => e * x) True.intro
        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        exact @Sums.pointwise _ _ _ _ _ _ false (sumEq (ticks e a b)) _ _ _ _ (@Sums.add ℝ _ ℤ _ _ _ _ _ _ (@Sums.self ℝ _ ℤ _ _ _ True.intro) (@Sums.self ℝ _ ℤ _ _ _ True.intro)) (Sums.mul_left _ 2 q1) True.intro q0)); intro; 
                      (set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1
                       let q2 := e * (Int.cast qi1 * e) + e * (Int.cast (m - qi1) * e)
                       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                       let q4 := 2 * (e * x)
                       let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                       have q7 := Eq.trans (@Cash.Rules.castIntNum ℝ q6 1) (@Cash.Proof.normNat ℝ q6 1)
                       have q8 := Eq.trans (@Cash.Rules.castIntAdd ℝ q6 (⌊a / e⌋) (⌊b / e⌋)) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.aj ℝ _ _ _))
                       let q9 : ℝ := Cash.Proof.pre (Int.cast ⌊a / e⌋) 1 Cash.Proof.eps
                       let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                       have q11 := @Cash.Proof.ajs ℝ q6 q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                       let q12 : ℝ := Cash.Proof.pre (Int.cast ⌊b / e⌋) 1 Cash.Proof.eps
                       have q13 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q10) (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)
                       have q14 := Cash.Proof.normAdd _ _ _ _ _ q8 q7 (Cash.Proof.left0 _ _ _ _ _ q11 q13)
                       let q15 := Cash.Proof.pre e 1 Cash.Proof.eps
                       have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q15) rfl
                       have q17 := Cash.Proof.preR e _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q9)
                       have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
                       let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
                       let q20 := Cash.Proof.pre e 1 q9
                       let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
                       have q22 := Cash.Proof.mulL _ _ _ _ _ _ q16 q18 (@Cash.Proof.ajs ℝ q6 q19 q21)
                       have q23 := Cash.Proof.preR e _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q12)
                       have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                       let q25 := Cash.Proof.node q21 q19
                       let q26 := Cash.Proof.pre e 1 q12
                       let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ q26
                       have q28 := Cash.Proof.mulL _ _ _ _ _ _ q22 q24 (@Cash.Proof.ajs ℝ q6 q25 q27)
                       have q29 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.castIntAdd ℝ _ _ _) q14) (@Cash.Proof.normAtom ℝ q6 e) q28
                       have q30 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                       have q31 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q6 2) q30
                       have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q26) (@Eq.refl Bool true)
                       have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q20) (@Eq.refl Bool true)
                       have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q15) rfl
                       let q35 := Cash.Proof.leaf ⟨1, 0, 1⟩ q20
                       have q36 := @Cash.Proof.aj ℝ q6 q35 (Cash.Proof.leaf ⟨1, 0, 1⟩ q15)
                       have q37 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 1⟩ q26) (Cash.Proof.node q35 (Cash.Proof.leaf ⟨1, 0, 1⟩ q15))
                       have q38 := Cash.Proof.mulL _ _ _ _ _ _ q32 (Cash.Proof.mulL _ _ _ _ _ _ q33 q34 q36) q37
                       have q39 := Eq.trans (@Cash.Rules.div_rule ℝ q6 (Int.cast m * e) 2) (Cash.Proof.normMul _ _ _ _ _ q29 q31 q38)
                       have q40 := Cash.Proof.preB e _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
                       have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q40 rfl
                       have q42 := Cash.Proof.preB e _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 q9)
                       have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q42 rfl
                       let q44 := Cash.Proof.pre e 2 q9
                       let q45 := Cash.Proof.leaf ⟨1, 0, 1⟩ q44
                       let q46 := Cash.Proof.pre e 2 Cash.Proof.eps
                       have q47 := @Cash.Proof.aj ℝ q6 q45 (Cash.Proof.leaf ⟨1, 0, 1⟩ q46)
                       have q48 := Cash.Proof.preB e _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 q12)
                       have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q48 rfl
                       let q50 := Cash.Proof.pre e 2 q12
                       have q51 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 1⟩ q50) (Cash.Proof.node q45 (Cash.Proof.leaf ⟨1, 0, 1⟩ q46))
                       have q52 := Cash.Proof.mulR _ _ _ _ _ _ q49 (Cash.Proof.mulR _ _ _ _ _ _ q43 q41 q47) q51
                       have q53 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 e) q39 q52
                       have q54 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q50) (@Eq.refl Bool true)
                       have q55 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q44) (@Eq.refl Bool true)
                       have q56 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q46) rfl
                       let q57 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
                       let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
                       have q59 := Cash.Proof.mulR _ _ _ _ _ _ q55 q56 (@Cash.Proof.aj ℝ q6 q57 q58)
                       let q60 := Cash.Proof.node q57 q58
                       let q61 := Cash.Proof.leaf ⟨1, 0, 0⟩ q50
                       have q62 := Cash.Proof.mulR _ _ _ _ _ _ q59 q54 (@Cash.Proof.aj ℝ q6 q60 q61)
                       have q63 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) q53 q62
                       let q64 : ℝ := Cash.Proof.pre (Int.cast qi1) 1 Cash.Proof.eps
                       have q65 := Cash.Proof.preR e _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q64)
                       have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 rfl
                       have q67 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Int.cast qi1)) (@Cash.Proof.normAtom ℝ q6 e) q66
                       have q68 := Cash.Proof.preB e _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 q64)
                       have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q68 rfl
                       have q70 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 e) q67 q69
                       have q71 := @Cash.Proof.cLeaf ℝ q6 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q72 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (Int.cast qi1)) q71
                       have q73 := Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.castIntAdd ℝ _ _ _) q14) q72 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                       have q74 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q65 rfl
                       have q75 := Cash.Proof.mulL _ _ _ _ _ _ q22 q74 (@Cash.Proof.ajs ℝ _ q25 _)
                       have q76 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre e 1 q64)) q25) q27
                       have q77 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.castIntSub ℝ q6 m qi1) q73) (@Cash.Proof.normAtom ℝ q6 e) (Cash.Proof.mulL _ _ _ _ _ _ q75 q24 q76)
                       have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                       have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q68 rfl
                       have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 rfl
                       have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
                       have q82 := @Cash.Proof.mulR ℝ _ q21 q19 q19 q57 q58 q60 q80 q81 (@Cash.Proof.aj ℝ q6 q57 q58)
                       let q83 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre e 2 q64)
                       have q84 := Cash.Proof.mulR _ _ _ _ _ _ q79 q82 (@Cash.Proof.aj ℝ q6 q83 q60)
                       have q85 := @Cash.Proof.ajs ℝ q6 q61 (Cash.Proof.node q83 q60)
                       have q86 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 e) q77 (Cash.Proof.mulR _ _ _ _ _ _ q78 q84 q85)
                       have q87 := Cash.Proof.normAdd _ _ _ _ _ q70 q86 (@Cash.Proof.right0 ℝ _ _ q61 _ q60 _ (@Cash.Proof.right0 ℝ _ q83 q60 _ _ q60 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q60))
                         (@Cash.Proof.aj ℝ q6 q60 q61))
                       have q88 := @Cash.Proof.cLeaf ℝ q6 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q89 := @Cash.Proof.cLeaf ℝ q6 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q90 := @Cash.Proof.cLeaf ℝ q6 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q91 := @Cash.Proof.both ℝ _ q57 q58 (Cash.Proof.leaf ⟨0, 1, 0⟩ q44) (Cash.Proof.leaf ⟨0, 1, 0⟩ q46) Cash.Proof.z Cash.Proof.z Cash.Proof.z q89 q90 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                       have q92 := Cash.Proof.both _ _ _ _ _ _ _ q91 q88 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                       have q93 := Cash.Proof.normSub _ _ _ _ _ q63 (Cash.Proof.normNeg _ _ _ q87 q92) q92
                       have q94 := fun (q5 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q4) => Cash.Proof.certify _ _ _ _ q93 q5
                       have q97 := fun (q95 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q2 q4 _ _ _ q87 (@Cash.Proof.normNeg ℝ _ q4 _ _ q63 q92) q92) q95
                       have q99 := @Cash.Proof.mzl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                       have q100 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q6) q99
                       have q102 := fun (q98 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q101 := (Cash.Proof.hadd _ _ _ _ _ q98 q100 (@Cash.Proof.azl ℝ q6 Cash.Proof.z) :); (Cash.Proof.hfalse q101 :)
                       have q105 := fun (q1 : ¬q2 = q4) => have q103 := (Or.resolve_left (Or.imp q94 q97 (Cash.Proof.neCases _ _ _ q1)) q102 :); have q104 := (Cash.Proof.hadd _ _ _ _ _ q103 (@Cash.Proof.hz ℝ q6)
                         (@Cash.Proof.azl ℝ q6 Cash.Proof.z) :); (Cash.Proof.hfalse q104 :)
                       exact Classical.byContradiction q105)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := ∑ i ∈ ticks e a b, e * (Int.cast i * e)
   let q3 := ∑ i ∈ ticks e a b, e * x
   let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q6 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q7 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q7
   let q9 := Cash.Proof.pre q3 1 Cash.Proof.eps
   let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
   let q11 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
   have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q8 (@Cash.Proof.aj ℝ q5 q10 q11)
   have q13 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => @Cash.Proof.certify _ q5 _ _ _ _ q12 q4
   have q15 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q15
   let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
   let q18 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
   have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q16 (@Cash.Proof.ajs ℝ q5 q17 q18)
   have q20 := fun (q14 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ q19 q14
   have q22 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ q2 _ q11 _ (@Cash.Proof.normAtom ℝ _ _) q8 (@Cash.Proof.aj ℝ _ _ q11)) h
   have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
   let q24 := ∑ i ∈ ticks e a b, e * (Int.cast (m - i) * e)
   let q25 := Cash.Proof.pre q24 1 Cash.Proof.eps
   have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q25) (@Eq.refl Bool true)
   let q27 := Cash.Proof.leaf ⟨0, 1, 0⟩ q25
   have q28 := Cash.Proof.mulL _ _ _ _ _ _ q26 q23 (@Cash.Proof.aj ℝ q5 q27 q17)
   have q29 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q9) rfl
   have q30 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 q3) q29
   let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
   have q32 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 q24) (@Cash.Proof.ajs ℝ q5 q17 q31)
   have q33 := @Cash.Proof.cLeaf ℝ q5 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q34 := @Cash.Proof.both ℝ _ q31 q17 q27 q11 Cash.Proof.z Cash.Proof.z Cash.Proof.z q33 q7 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   let q35 := Cash.Proof.leaf ⟨2, 0, 0⟩ q9
   let q36 := Cash.Proof.node q27 q35
   have q37 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q35 q27) (@Cash.Proof.aj ℝ q5 q36 q11)
   have q38 := Cash.Proof.normSub _ _ _ _ _ q30 (Cash.Proof.normNeg _ _ _ q32 q34) q37
   have q39 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q38 z
   have q40 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q25) rfl
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q9) rfl
   let q42 := Cash.Proof.leaf ⟨0, 2, 0⟩ q9
   have q43 := Cash.Proof.mulL _ _ _ _ _ _ q40 q41 (@Cash.Proof.aj ℝ q5 q31 q42)
   let q44 := Cash.Proof.node q31 q42
   have q45 := Cash.Proof.mulL _ _ _ _ _ _ q43 q23 (@Cash.Proof.aj ℝ q5 q44 q17)
   have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q9) rfl
   have q47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
   have q48 := Cash.Proof.mulL _ _ _ _ _ _ q46 q47 (@Cash.Proof.aj ℝ _ q35 _)
   have q50 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q51 := @Cash.Proof.left1 ℝ _ q31 q42 q35 Cash.Proof.z q31 q50 (@Cash.Proof.azr ℝ q5 q31)
   have q52 := @Cash.Proof.aLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   have q53 := @Cash.Proof.both ℝ _ q44 q17 q35 (Cash.Proof.leaf ⟨0, 2, 0⟩ q6) q31 q11 (Cash.Proof.node q31 q11) q51 q52 (@Cash.Proof.aj ℝ q5 q31 q11)
   have q55 := @Cash.Proof.cLeaf ℝ q5 q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q56 := Cash.Proof.both _ _ _ _ _ _ _ q55 q7 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q58 := fun (q21 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q10 q11)) => have q49 := (Cash.Proof.hmul _ _ _ _ _ q21 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q48 :); have q54 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
     (Cash.Proof.heqMul _ _ _ q39 q45) q49 q53 :); have q57 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q22 q28) q54 q56 :); (Cash.Proof.hfalse q57 :)
   have q60 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q9) rfl
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
   have q62 := Cash.Proof.mulL _ _ _ _ _ _ q60 q61 (@Cash.Proof.aj ℝ _ q42 _)
   have q64 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q65 := @Cash.Proof.left1 ℝ _ q27 q35 q42 Cash.Proof.z q27 q64 (@Cash.Proof.azr ℝ q5 q27)
   have q66 := @Cash.Proof.aLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
   have q67 := @Cash.Proof.both ℝ _ q36 q11 q42 (Cash.Proof.leaf ⟨2, 0, 0⟩ q6) q27 q17 (Cash.Proof.node q27 q17) q65 q66 (@Cash.Proof.aj ℝ q5 q27 q17)
   have q69 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q70 := Cash.Proof.both _ _ _ _ _ _ _ q33 q69 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q72 := fun (q59 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q18 q17)) => have q63 := (Cash.Proof.hmul _ _ _ _ _ q59 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q62 :);
     have q68 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q39 q63 q67 :); have q71 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q22 q68 q70 :); (Cash.Proof.hfalse q71 :)
   have q74 := fun (q1 : ¬q2 = q3) => Or.elim (Or.imp q13 q20 (Cash.Proof.neCases _ _ _ q1)) q58 q72
   exact Classical.byContradiction q74)

end Mesh

namespace Scale
variable {G : Scale}

def tickMeasure {e : ℝˢ} (p : 0 < e) (a b : ℝˢ) : HMeasure ℝˢ :=
  Transfer.Prog.read ((_ : (_ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < (delta% ρ.2) }) × ℝ) × ℝ) (fun (ρ : (_ : (_ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < (delta% ρ.2) }) × ℝ) × ℝ) => FMeasure ℝ) (fun
    (ρ : (_ : (_ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < (delta% ρ.2) }) × ℝ) × ℝ) => Mesh.measure (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Subtype.property ((_ : PUnit.{1}) × ℝ) (fun ρ =>
         0 < ρ.2) hpb0.fst.fst))) : ∀ (ρ : (_ : (_ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < (delta% ρ.2) }) × ℝ) × ℝ), OfNat.ofNat (nat_lit 0) < (delta% (delta% (delta% (delta% ρ.1).1).1).2)) ρ) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < (delta% ρ.2) }) × ℝ) (fun (ρ : (_ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < (delta% ρ.2) }) × ℝ) => ℝ) (fixed ℝ) (Transfer.Prog.push { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < (delta% ρ.2) } (fun (ρ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < (delta% ρ.2) }) => ℝ) (fixed ℝ) (Transfer.Prog.assumeProof ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => OfNat.ofNat (nat_lit 0) < (delta% ρ.2)) (OfNat.ofNat (nat_lit 0) < e) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty e) p) a) b) (HMeasure (fixed ℝ)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q25 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q23 := (fun (q2 : ShelfModel.Sample → ℝ)
         (q3 : Rep q1 e q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ e _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q22 := (fun (q7 : Reidx q1)
         (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ e _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
         have q14 := (@Transfer.Prog.models_assumeProof q7.stage ((_ : PUnit.{1}) × ℝ) (fun ρ => 0 < ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty e) p (fun i => ⟨PUnit.unit, q2 (q7.run i)⟩) q8 q13 :);
         have q20 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q7.stage a q9) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ q9 q14 q10 :); have q18 := (fun (q11 : ShelfModel.Sample → ℝ)
         (q12 : Rep q7.stage b q11) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ b _ q11 q15 q12 :); have q17 := (Transfer.Prog.fits _ (fun ρ => FMeasure ℝ) (fun ρ => Mesh.measure ρ.1.1.2 ρ.1.2 ρ.2) _ (HMeasure
         (fixed ℝ)) _ q16 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage Type ℝ))) :); (Transfer.doneBase q7.stage _ q17 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℝ) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℝ) q20 :) :); (Transfer.dischargeProof _ _ _ p _ q6 q22 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q23 :)
       exact Transfer.doneClose _ _ q25))

def mesh (_ : Scale) := horizonH⁻¹

theorem mesh_spec (G : Scale) : 0 < G.mesh ∧ G.Tiny G.mesh := by unfold mesh; (set_option backward.isDefEq.respectTransparency false in
                                                                               let q2 := horizonH⁻¹
                                                                               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                               let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                               let q6 := Tropic.Step.one q5
                                                                               have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                                               have q9 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => horizonH) fun h => q2) }) 0 q6 9 rfl rfl
                                                                               have q10 := Tropic.Mag.ofUnit _ _ (v G) _ (Tropic.Mag.ofOne _ _ _ q9)
                                                                               let q12 := Tropic.Step.zero q5
                                                                               have q13 := Tropic.Step.inv_good q5 horizonH q2 rfl true true
                                                                               have q14 := Tropic.Step.inv_good q5 horizonH q2 rfl false false
                                                                               have q17 := fun (q11 : Tropic.Good q5 false false horizonH) => have q15 := (Iff.mp q13 (Tropic.Step.of_zero q5 q2 true (Iff.mpr q14 q11)) :);
                                                                                 (@Iff.mp (0 < horizonH) (¬Tropic.Good q5 true true horizonH) (Tropic.Op.ltNot q5 q12 horizonH) (And.left horizon_inf) q15 :)
                                                                               have q18 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => horizonH) fun h => q2) }) 1 horizonH 9 rfl rfl
                                                                               have q19 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => horizonH) fun h => q2) }) 2 q2 9 rfl rfl
                                                                               have q20 := Tropic.Mag.ofInv _ _ _ _ q18 _ _ q19 (@Eq.refl (Obj.El (fixed ℝ)) q2) q17
                                                                               have q21 := Tropic.Mag.ofUnit _ _ (v G) _ (Tropic.Mag.negUnit _ _ _ q20)
                                                                               have q25 := fun (q23 : Tropic.Good q5 true true q2) => @Iff.mp (0 < horizonH) (¬Tropic.Good q5 true true horizonH) (Tropic.Op.ltNot q5 q12 horizonH)
                                                                                 (And.left horizon_inf) (@Iff.mp _ _ q13 q23)
                                                                               have q26 := @Iff.mpr (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 q12 q2) q25
                                                                               have q31 := @Iff.mp _ (¬Tropic.Cmp q5 (v G) horizonH q6) (Iff.refl (¬Grow (v G) horizonH 1)) (below G)
                                                                               have q32 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => horizonH) fun h => q2) }) (Tropic.Pack.plus
                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                 (Nat.pow 9 0)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus
                                                                                 (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))))) 9 rfl rfl
                                                                               have q34 := fun (q1 : ¬(0 < q2 ∧ Tiny G q2)) => have q28 := (fun (q22 : ¬Tropic.Cmp q5 (v G) q6 q2) => have q27 := (@And.intro _ (Tiny G q2) q26 (@Iff.mpr _ _
                                                                                 (@Iff.refl _) q22) :); (q1 q27 :) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ q9 _ _ q19 (Classical.byContradiction q28) q8 (Tropic.Mag.rootMark q5 (v G)) :);
                                                                                 have q30 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q10 2) _ (Tropic.Mag.plus _ _ _ _ q21 _ q29) :);
                                                                                 have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q18 q31 q8 _ q30 q32 :); (Tropic.Mag.finish _ _ q33 :)
                                                                               exact Classical.byContradiction q34)

/-- Grid measure on (a,b], with moderation arguments to enable
`ModMass` instance synthesis. -/
def line (G : Scale) (a b : ℝˢ) (_ : G.Mod a) (_ : G.Mod b) :=
  tickMeasure G.mesh_spec.1 a b

theorem legal_line : Legal (line G) := by unfold line; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : Obj.El (↑J ⟶ᵢ ↑I)) (x : Obj.El ↑J → Obj.El (fixed ℝ)) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : Obj.El (↑J_1 ⟶ᵢ ↑J))
                                            (x_1 : Obj.El ↑J_1 → Obj.El (fixed ℝ)) (a : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : Obj.El (↑J_2 ⟶ᵢ ↑J_1)) (x_2 : ∀ (j : Obj.El ↑J_2), Mod G (x (ieval r (ieval r_1 j)))) (a : Plot x_2) =>
                                            plot_fun fun (J_3 : Probe) (r_2 : Obj.El (↑J_3 ⟶ᵢ ↑J_2)) (x_3 : ∀ (j : Obj.El ↑J_3), Mod G (x_1 (ieval r_1 (ieval r_2 j)))) (a : Plot x_3) => Transfer.Prog.plot_read
                                            ((_ : (_ : { ρ : (_ : PUnit.{1}) × ℝ // 0 < ρ.2 }) × ℝ) × ℝ) (fun (ρ : (_ : (_ : { ρ : (_ : PUnit.{1}) × ℝ // 0 < ρ.2 }) × ℝ) × ℝ) => FMeasure ℝ) (fun
                                            (ρ : (_ : (_ : { ρ : (_ : PUnit.{1}) × ℝ // 0 < ρ.2 }) × ℝ) × ℝ) => Mesh.measure ((fun (ρ : (_ : (_ : { ρ : (_ : PUnit.{1}) × ℝ // 0 < ρ.2 }) × ℝ) × ℝ) => ρ.1.1.2) ρ) ρ.1.2 ρ.2)
                                            (Transfer.Prog.plot_push ((_ : { ρ : (_ : PUnit.{1}) × ℝ // 0 < ρ.2 }) × ℝ) (fun (ρ : (_ : { ρ : (_ : PUnit.{1}) × ℝ // 0 < ρ.2 }) × ℝ) => ℝ)
  (Transfer.Prog.plot_push { ρ : (_ : PUnit.{1}) × ℝ // 0 < ρ.2 } (fun (ρ : { ρ : (_ : PUnit.{1}) × ℝ // 0 < ρ.2 }) => ℝ) (legal_auto (Transfer.Prog.assumeProof ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => 0 < ρ.2) (0 < mesh G)
  (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty (mesh G)) ((fun (G : Scale) => (mesh_spec G).left) G)) J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))

variable {a b c d : ℝˢ}

theorem line_supp {ma mb} {t} (h : t ∈ supp (G.line a b ma mb)) : a < t ∧ t ≤ b := by
  unfold line at h
  (suffices q0 : ∀ (capture : ℝ), ∀ (x9 : 0 < capture), ∀ {x10 : ℝ}, ∀ {x11 : ℝ}, ∀ {x12 : ℝ}, (@Membership.mem ℝ (Finset ℝ) _ (@FMeasure.supp ℝ (@Mesh.measure capture (tickMeasure._proof_1
     ⟨⟨⟨⟨PUnit.unit, capture⟩, x9⟩, x10⟩, x11⟩) x10 x11)) x12) → x10 < x12 ∧ x12 ≤ x11 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      have q17 := And.left (mesh_spec G)
      let q18 := tickMeasure q17 a b
      have q43 := fun (q19 : ShelfModel.Stage) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q19) (@Transfer.tr_std q19 ℝ 0) :); have q41 := (fun (q20 : ShelfModel.Sample → ℝ)
        (q21 : Rep q19 (mesh G) q20) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (mesh G) _ q20 q22 q21 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q23 :); have q40 := (fun (q25 : Reidx q19)
        (q26 : ∀ (i : ShelfModel.Sample), 0 < q20 (q25.run i)) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (mesh G) _ (fun i => q20 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q21 q25) :);
        have q32 := (@Transfer.Prog.models_assumeProof q25.stage ((_ : PUnit.{1}) × ℝ) (fun ρ => 0 < ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q4 Transfer.Prog.empty (mesh G)) q17 (fun i => ⟨PUnit.unit, q20 (q25.run i)⟩) q26 q31 :);
        have q38 := (fun (q27 : ShelfModel.Sample → ℝ) (q28 : Rep q25.stage a q27) => have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q27 q32 q28 :); have q36 := (fun (q29 : ShelfModel.Sample → ℝ)
        (q30 : Rep q25.stage b q29) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _ q29 q33 q30 :); have q35 := (Transfer.Prog.fits _ (fun ρ => FMeasure ℝ) (fun ρ => Mesh.measure ρ.1.1.2 ρ.1.2 ρ.2) _ (HMeasure q4) _ q34
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q25.stage) (@Transfer.tr_std q25.stage Type ℝ))) :); (Transfer.doneBase q25.stage _ q35 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25.stage Type ℝ) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25.stage Type ℝ) q38 :) :); (Transfer.dischargeProof _ _ _ q17 _ q24 q40 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type ℝ) q41 :)
      have q76 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q74 := (fun (q2 : ShelfModel.Sample → ℝ)
        (q3 : Rep q1 (mesh G) q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (mesh G) _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q6 :); have q72 := (fun (q8 : Reidx q1)
        (q9 : ∀ (i : ShelfModel.Sample), 0 < q2 (q8.run i)) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q8.stage)
        (@Transfer.tr_std q8.stage Type ℝ) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (mesh G) _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :);
        have q45 := (@Transfer.Prog.models_assumeProof q8.stage ((_ : PUnit.{1}) × ℝ) (fun ρ => 0 < ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q4 Transfer.Prog.empty (mesh G)) q17 (fun i => ⟨PUnit.unit, q2 (q8.run i)⟩) q9 q44 :);
        have q70 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q8.stage a q10) => have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q10 q45 q11 :); have q68 := (fun (q12 : ShelfModel.Sample → ℝ) (q13 : Rep q8.stage b q12) =>
        have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _ q12 q46 q13 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q43) _ q47 :); have q49 := (@Transfer.Prog.models_push q8.stage
        ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure q4) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) q18 (fun i => ⟨PUnit.unit, ℝ⟩) (fun (i : ShelfModel.Sample) =>
        Mesh.measure (e := q2 (q8.run i)) (Sigma.mk (β := fun (ρ : (_ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) => ℝ)
        ⟨Sigma.mk (β := fun (ρ : PUnit.{1}) => ℝ) PUnit.unit (q2 (q8.run i)), q9 i⟩ (q10 i)) (q12 i)).1.1.2 (q10 i) (q12 i)) q16 q48 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@supp._proof_1 q4 q18) _ q49 :);
        have q51 := (@Transfer.Prog.models_push q8.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset q4) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) (supp q18) (fun i =>
        ⟨PUnit.unit, ℝ⟩) (fun (i : ShelfModel.Sample) => FMeasure.supp (Mesh.measure (e := q2 (q8.run i)) (Sigma.mk (β := fun (ρ : (_ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × ℝ) => ℝ) (Sigma.mk (β := fun
        (ρ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) => ℝ) ⟨Sigma.mk (β := fun (ρ : PUnit.{1}) => ℝ) PUnit.unit (q2 (q8.run i)), q9 i⟩ (q10 i)) (q12 i)).1.1.2 (q10 i) (q12 i))) q16 q50 :); have q66 := (fun
        (q14 : ShelfModel.Sample → ℝ) (q15 : Rep q8.stage t q14) => have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q4 _ t _ q14 q51 q15 :); have q53 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q52 :);
        have q65 := (fun (q54 : Reidx q8.stage) (q55 : ∀ (i : ShelfModel.Sample), q14 (q54.run i) ∈ FMeasure.supp (Mesh.measure (e := q2 (q8.run (q54.run i))) (Sigma.mk (β := fun
        (ρ : (_ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) => ℝ) (⟨Sigma.mk (β := fun (ρ : PUnit.{1}) => ℝ) PUnit.unit
        (q2 (q8.run (q54.run i))), q9 (q54.run i)⟩ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) (q10 (q54.run i))) (q12 (q54.run i))).1.1.2 (q10 (q54.run i)) (q12 (q54.run i)))) => have q56 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q4 _ a _ (fun i => q10 (q54.run i)) (@Transfer.Prog.models_empty q54.stage) (Rep.reidx q11 q54) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ t _ (fun i => q14 (q54.run i)) q56 (Rep.reidx q15 q54) :);
        have q58 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ t _ (fun i => q14 (q54.run i)) (@Transfer.Prog.models_empty q54.stage) (Rep.reidx q15 q54) :);
        have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _ (fun i => q12 (q54.run i)) q59 (Rep.reidx q13 q54) :); have q61 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q60 :); have q63 := (fun
        (q62 : ShelfModel.Sample) => q0 _ (q9 (q54.run q62)) (q55 q62) :); have q64 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q58 q61) q63 :); (Transfer.doneBase q54.stage _ q64 :) :);
        (Transfer.dischargeProof _ _ _ h _ q53 q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℝ) q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℝ) q68 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℝ) q70 :) :); (Transfer.dischargeProof _ _ _ (id (And.left (mesh_spec G))) _ q7 q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q74 :)
      exact Transfer.doneClose _ _ q76); clear a b line_supp ma mb t h; intro capture capture a b t h)
  exact Mesh.measure_supp _ h

set_option maxHeartbeats 4000000 in
theorem line_mass_approx (ma mb) :
    mass (G.line a b ma mb) =ₐ[G.v] max (b-a) 0 := by
  have : |mass (G.line a b ma mb) - max (b-a) 0| ≤ G.mesh := by
    unfold line; (suffices q0 : ∀ (capture : ℝ), ∀ (x7 : 0 < capture), ∀ {x8 : ℝ}, ∀ {x9 : ℝ}, @LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (@HSub.hSub ℝ ℝ ℝ _ (@FMeasure.mass ℝ (@Mesh.measure capture (tickMeasure._proof_1
                    ⟨⟨⟨⟨PUnit.unit, capture⟩, x7⟩, x8⟩, x9⟩) x8 x9)) (max (x9 - x8) 0))) capture from (by
                     set_option backward.isDefEq.respectTransparency false in
                     let q4 := fixed ℝ
                     have q17 := And.left (mesh_spec G)
                     let q18 := tickMeasure q17 a b
                     let q19 := mass q18
                     let q20 := max (b - a) 0
                     let q21 := q19 - q20
                     have q26 := fun (q14 : ShelfModel.Stage) => have q24 := (fun (q15 : ShelfModel.Sample → ℝ) (q16 : Rep q14 q21 q15) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q21 _ q15
                       (@Transfer.Prog.models_empty q14) q16 :); have q23 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q4 _ q22 (@Transfer.tr_std q14 Type ℝ) :); (Transfer.doneBase q14 _ q23 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type ℝ) q24 :)
                     have q52 := fun (q28 : ShelfModel.Stage) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q28) (@Transfer.tr_std q28 ℝ 0) :); have q50 := (fun
                       (q29 : ShelfModel.Sample → ℝ) (q30 : Rep q28 (mesh G) q29) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (mesh G) _ q29 q31 q30 :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                       ρ.1.2 < ρ.2) _ _ q32 :); have q49 := (fun (q34 : Reidx q28) (q35 : ∀ (i : ShelfModel.Sample), 0 < q29 (q34.run i)) => have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (mesh G) _ (fun i => q29 (q34.run i))
                       (@Transfer.Prog.models_empty q34.stage) (Rep.reidx q30 q34) :); have q41 := (@Transfer.Prog.models_assumeProof q34.stage ((_ : PUnit.{1}) × ℝ) (fun ρ => 0 < ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ =>
                       ℝ) q4 Transfer.Prog.empty (mesh G)) q17 (fun i => ⟨PUnit.unit, q29 (q34.run i)⟩) q35 q40 :); have q47 := (fun (q36 : ShelfModel.Sample → ℝ) (q37 : Rep q34.stage a q36) => have q42 := (Transfer.Prog.models_push _
                       (fun ρ => ℝ) q4 _ a _ q36 q41 q37 :); have q45 := (fun (q38 : ShelfModel.Sample → ℝ) (q39 : Rep q34.stage b q38) => have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _ q38 q42 q39 :);
                       have q44 := (Transfer.Prog.fits _ (fun ρ => FMeasure ℝ) (fun ρ => Mesh.measure ρ.1.1.2 ρ.1.2 ρ.2) _ (HMeasure q4) _ q43 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
                       (@Transfer.Prog.models_empty q34.stage) (@Transfer.tr_std q34.stage Type ℝ))) :); (Transfer.doneBase q34.stage _ q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34.stage Type ℝ) q45 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34.stage Type ℝ) q47 :) :); (Transfer.dischargeProof _ _ _ q17 _ q33 q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 Type ℝ) q50 :)
                     have q86 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q84 := (fun
                       (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 (mesh G) q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (mesh G) _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q6 :);
                       have q82 := (fun (q8 : Reidx q1) (q9 : ∀ (i : ShelfModel.Sample), 0 < q2 (q8.run i)) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ)
                       (@Transfer.Prog.models_empty q8.stage) (@Transfer.tr_std q8.stage Type ℝ) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (mesh G) _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage)
                       (Rep.reidx q3 q8) :); have q54 := (@Transfer.Prog.models_assumeProof q8.stage ((_ : PUnit.{1}) × ℝ) (fun ρ => 0 < ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q4 Transfer.Prog.empty (mesh G)) q17 (fun i =>
                       ⟨PUnit.unit, q2 (q8.run i)⟩) q9 q53 :); have q80 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q8.stage a q10) => have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q10 q54 q11 :); have q78 := (fun
                       (q12 : ShelfModel.Sample → ℝ) (q13 : Rep q8.stage b q12) => have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _ q12 q55 q13 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _
                       (Transfer.doneClose _ _ q52) _ q56 :); have q58 := (@Transfer.Prog.models_push q8.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure q4) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                       (GermKit.U.standard Type) Transfer.Prog.empty q4) q18 (fun i => ⟨PUnit.unit, ℝ⟩) (fun (i : ShelfModel.Sample) => Mesh.measure (e := q2 (q8.run i)) (Sigma.mk (β := fun
                       (ρ : (_ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) => ℝ) ⟨Sigma.mk (β := fun (ρ : PUnit.{1}) =>
                       ℝ) PUnit.unit (q2 (q8.run i)), q9 i⟩ (q10 i)) (q12 i)).1.1.2 (q10 i) (q12 i)) q27 q57 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@mass._proof_1 q4 q18) _ q58 :); have q60 := (Transfer.Prog.models_push _
                       (fun ρ => ℝ) q4 _ q19 _ (fun (i : ShelfModel.Sample) => FMeasure.mass (Mesh.measure (e := q2 (q8.run i)) (Sigma.mk (β := fun (ρ : (_ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × ℝ) => ℝ) (Sigma.mk
                       (β := fun (ρ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) => ℝ) (⟨Sigma.mk (β := fun (ρ : PUnit.{1}) => ℝ) PUnit.unit (q2
                       (q8.run i)), q9 i⟩ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) (q10 i)) (q12 i)).1.1.2 (q10 i) (q12 i))) (@Transfer.Prog.models_empty q8.stage) q59 :); have q61 := (Transfer.Prog.models_push _
                       (fun ρ => ℝ) q4 _ b _ q12 (@Transfer.Prog.models_empty q8.stage) q13 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q10 q61 q11 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _
                       (@instSubHy._proof_1 ℝ Real.instSub b a) _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (b - a) _ (fun i => q12 i - q10 i) (@Transfer.Prog.models_empty q8.stage) q63 :);
                       have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) q64 (@Transfer.tr_std q8.stage ℝ 0) :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax
                       (b - a) 0) _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q20 _ (fun i => max (q12 i - q10 i) 0) q60 q66 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _
                       (@instSubHy._proof_1 ℝ Real.instSub q19 q20) _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q21 _ (fun (i : ShelfModel.Sample) => FMeasure.mass (Mesh.measure (e := q2 (q8.run i)) (Sigma.mk
                       (β := fun (ρ : (_ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) => ℝ) (⟨Sigma.mk (β := fun
                       (ρ : PUnit.{1}) => ℝ) PUnit.unit (q2 (q8.run i)), q9 i⟩ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) (q10 i)) (q12 i)).1.1.2 (q10 i) (q12 i)) - max (q12 i - q10 i) (OfNat.ofNat (nat_lit 0)))
                       (@Transfer.Prog.models_empty q8.stage) q68 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _ q69 :); have q71 := (Transfer.rep_rewrite _ _ _ (@internal_abs ℝ _ _ _) _ _ q70 :);
                       have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|q21|) _ (fun (i : ShelfModel.Sample) => |FMeasure.mass (Mesh.measure (e := q2 (q8.run i)) (Sigma.mk (β := fun
                       (ρ : (_ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) => ℝ) (⟨Sigma.mk (β := fun (ρ : PUnit.{1}) =>
                       ℝ) PUnit.unit (q2 (q8.run i)), q9 i⟩ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) (q10 i)) (q12 i)).1.1.2 (q10 i) (q12 i)) - max (q12 i - q10 i) (OfNat.ofNat (nat_lit 0))|)
                       (@Transfer.Prog.models_empty q8.stage) q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (mesh G) _ (fun i => q2 (q8.run i)) q72 (Rep.reidx q3 q8) :); have q74 := (Transfer.Prog.tr_readProp _
                       (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q73 :); have q76 := (fun (q75 : ShelfModel.Sample) => @q0 _ (q9 q75) (q10 q75) (q12 q75) :); (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q74 q76) :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℝ) q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℝ) q80 :) :); (Transfer.dischargeProof _ _ _ (id (And.left
                       (mesh_spec G))) _ q7 q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q84 :)
                     exact Transfer.doneClose _ _ q86); clear a b line_mass_approx ma mb; intro capture capture a b); exact Mesh.measure_mass _
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := mass (line G a b ma mb)
   let q3 := max (b - a) 0
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.two q6
   let q8 := q2 - q3
   let q9 := mesh G
   have q12 := fun (q10 : Tropic.Good q6 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q6 true true q9) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q9) (And.left (mesh_spec G)) (Tropic.Step.of_zero q6 q9 true q10)
   have q15 := @Iff.mp _ (¬Tropic.Cmp q6 (v G) (Tropic.Step.one q6) q9) (Iff.refl (¬Grow (v G) 1 q9)) (And.right (mesh_spec G))
   let q16 := |q2 - q3|
   let q17 := Tropic.Op.sub q6 q16 q9
   let q18 := Tropic.Op.sub q6 q16 (Tropic.Op.neg q6 q8)
   let q19 : (Tropic.Basis q6) := { base := 23, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => q17) fun h => Tropic.Step.one q6)) (Tropic.fork q6 5 (Tropic.fork q6 4
     (fun h => Tropic.Op.neg q6 q8) fun h => Tropic.Step.zero q6) (Tropic.fork q6 6 (fun h => q18) (Tropic.fork q6 7 (fun h => q16) fun h => Tropic.Op.sub q6 q16 q8))) }
   have q20 := Tropic.spot_intro q6 q19 3 (Tropic.Step.one q6) 23 rfl rfl
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q19 q18 _ (@Tropic.spot_intro q6 q19 6 q18 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 4 _ 23 rfl rfl) q16 _ (@Tropic.spot_intro q6 q19 7 q16 23 rfl rfl)
     (@Tropic.Op.subRow q6 q16 _)) _ (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.radd q6 q19 q17 _ (Tropic.spot_intro q6 q19 2 q17 23 rfl rfl) q9 _ (Tropic.spot_intro q6 q19 0 q9 23 rfl rfl) q16 _ (@Tropic.spot_intro q6 q19 7 q16 23 rfl rfl)
     (@Tropic.Op.subRow q6 q16 q9)))
   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 4 _ 23 rfl rfl) q8 _ (Tropic.spot_intro q6 q19 1 q8 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 5 _ 23 rfl rfl)
     (@Tropic.Op.negRow q6 q8))) _ q27
   have q29 := Tropic.spot_intro q6 q19 5 (Tropic.Step.zero q6) 23 rfl rfl
   have q30 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q8 _ q28) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Lin.ofGood _ _ false q8 true _ _ q29 rfl)
   have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 4 _ 23 rfl rfl) q8 _ (Tropic.spot_intro q6 q19 1 q8 23 rfl rfl) _ _ q29 (@Tropic.Op.negRow q6 q8)) _ (@Tropic.Lin.rzNeg q6 q19 _
     (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 8 _ 23 rfl rfl) q8 _ (Tropic.spot_intro q6 q19 1 q8 23 rfl rfl) q16 _ (@Tropic.spot_intro q6 q19 7 q16 23 rfl rfl) (@Tropic.Op.subRow q6 q16 q8)))
   have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.radd q6 q19 q18 _ (Tropic.spot_intro q6 q19 6 q18 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 4 _ 23 rfl rfl) q16 _ (@Tropic.spot_intro q6 q19 7 q16 23 rfl rfl)
     (@Tropic.Op.subRow q6 q16 _))) _ (@Tropic.Lin.rzTimes q6 q19 _ (@Tropic.Lin.radd q6 q19 q17 _ (Tropic.spot_intro q6 q19 2 q17 23 rfl rfl) q9 _ (Tropic.spot_intro q6 q19 0 q9 23 rfl rfl) q16 _
     (@Tropic.spot_intro q6 q19 7 q16 23 rfl rfl) (@Tropic.Op.subRow q6 q16 q9)) 2)
   have q37 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q35 _ q36)
   have q38 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6))
   have q39 := Tropic.Lin.plus _ _ _ _ _ q37 (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q29 q38)
   have q42 := @Iff.mp _ (Tropic.Good q6 true true q17) (Tropic.Op.leSub q6 q16 q9) this
   have q43 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q6 q19 2 q17 23 rfl rfl) q42
   have q44 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) q43 2
   have q45 := Tropic.Lin.ofGood _ _ true q18 false _ _ (@Tropic.spot_intro q6 q19 8 _ 23 rfl rfl) (@Tropic.Op.maxX q6 q8 _)
   have q46 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 8)) q45 _ q44
   have q66 := Tropic.Lin.ofGood _ _ true q17 false _ _ (Tropic.spot_intro q6 q19 6 q18 23 rfl rfl) (@Tropic.Op.maxY q6 q8 _)
   have q67 := Tropic.Lin.ofGood _ _ true q17 false _ _ (@Tropic.spot_intro q6 q19 8 _ 23 rfl rfl) (@Tropic.Op.maxX q6 q8 _)
   have q68 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 8)) q67 (Tropic.Pack.spot (Nat.pow 23 6)) q66
   have q69 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q19 _ q17 _ (Tropic.Lin.rzPlus _ _ _ q35 _ q36)) (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q29 q38)
   have q78 := Tropic.checked q6 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
   have q80 := fun (q1 : ¬AlmostEq (v G) q2 q3) => have q14 := (fun (q13 : ¬Tropic.Cmp q6 (v G) (Tropic.Step.one q6) q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q13) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _ q20 _ _
     (Tropic.spot_intro q6 q19 1 q8 23 rfl rfl) (Classical.byContradiction q14) (Tropic.Step.cmp_z _ _ _ _ q15) (Tropic.Mag.rootMark q6 (v G)) :); have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14)
     (Tropic.Step.cmp_z _ _ _ _ q15) :); have q25 := (fun (q4 : Tropic.Cmp q6 q7 q8 q9) => have q23 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 1 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q19 0 q9 23 rfl rfl) q4 q22
     (Tropic.Mag.twoMark q6 (v G)) :); have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q9 23 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 3 _ 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@mesh_spec G))) q12 _
     (Tropic.Mag.plus _ _ _ _ q21 _ q23) (@Tropic.checked q6 q19 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q24 :) :); have q31 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q19 0 q9 23 rfl rfl) q25 :); have q55 := (fun
     (q32 : Tropic.Cmp q6 q7 q8 q18) => have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 1 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q19 6 q18 23 rfl rfl) q32 q22 (Tropic.Mag.rootMark q6 q7) :); have q50 := (fun
     (q48 : Tropic.Good q6 true true q18) => have q49 := (Tropic.Step.sign_zero _ q18 (@Tropic.Op.maxY q6 q8 _) q48 :); (Tropic.Step.cmp_link _ _ _ _ q32 q22 q49 :) :); have q52 := (fun (q34 : ¬Tropic.Cmp q6 q7 q18 q9) =>
     have q40 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q19 0 q9 23 rfl rfl) q34 :); have q41 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q40 2 :);
     have q47 := (Tropic.Lin.plus _ _ _ _ _ q39 _ (Tropic.Lin.plus _ _ _ _ _ q41 _ q46) :); (Tropic.Lin.finish q6 q19 true q18 true (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q6 q19 6 q18 23 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot
     (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) 2))) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) 2) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) 2)))) q47 0 (@Tropic.checked q6 q19 _ 23 rfl rfl) q50 :) :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q19 6 q18 23 rfl rfl) _ _ (Tropic.spot_intro q6 q19 0 q9 23 rfl rfl) (Classical.byContradiction q52) (Tropic.Step.cmp_link _ _ _ _ q32 q22) (Tropic.Mag.rootMark q6 q7) :);
     have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 0 q9 23 rfl rfl) _ _ (Tropic.spot_intro q6 q19 1 q8 23 rfl rfl) q25 q12 _ (Tropic.Mag.plus _ _ _ _ q33 _ q53) (@Tropic.checked q6 q19 _ 23 rfl rfl) :);
     (Tropic.Mag.finish _ _ q54 :) :); have q56 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q19 6 q18 23 rfl rfl) q55 :); have q61 := (fun (q26 : ¬Tropic.Cmp q6 q7 q8 q17) =>
     have q57 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q19 2 q17 23 rfl rfl) q26 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q56 (Tropic.Pack.spot
     (Nat.pow 23 2)) q57 :); have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 0)) q31 _ q58 :); (Tropic.Lin.finish q6 q19 false q8 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q6 q19 1 q8 23 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q59) 0 (@Tropic.checked q6 q19 _ 23 rfl rfl) q22 :) :);
     have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 1 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q19 2 q17 23 rfl rfl) (Classical.byContradiction q61) q22 (Tropic.Mag.rootMark q6 q7) :); have q73 := (fun
     (q71 : Tropic.Good q6 true false q17) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q61) q22 (Tropic.Step.sign_zero _ _ q71 q42) :); have q75 := (fun (q63 : ¬Tropic.Cmp q6 q7 q17 q9) =>
     have q64 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q19 0 q9 23 rfl rfl) q63 :); have q65 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q64 2 :);
     have q70 := (Tropic.Lin.plus _ _ _ _ _ q69 _ (Tropic.Lin.plus _ _ _ _ _ q65 _ q68) :); (Tropic.Lin.finish q6 q19 true q17 false (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q6 q19 2 q17 23 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot
     (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) 2))) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) 2) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 6))))) q70 1 (@Tropic.checked q6 q19 _ 23 rfl rfl) q73 :) :); have q76 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q61) q22 :);
     have q77 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 2 q17 23 rfl rfl) _ _ (Tropic.spot_intro q6 q19 0 q9 23 rfl rfl) (Classical.byContradiction q75) q76 (Tropic.Mag.rootMark q6 q7) :);
     have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 0 q9 23 rfl rfl) _ _ (Tropic.spot_intro q6 q19 1 q8 23 rfl rfl) q25 q12 _ (Tropic.Mag.plus _ _ _ _ q62 _ q77) q78 :); (Tropic.Mag.finish _ _ q79 :)
   exact Classical.byContradiction q80)

instance (ma mb) : G.ModMass (G.line a b ma mb) := ⟨by (set_option backward.isDefEq.respectTransparency false in
                                                        let q2 := mass (line G a b ma mb)
                                                        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                        let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                        let q6 := Tropic.Step.two q5
                                                        let q7 := max (b - a) 0
                                                        let q8 := Tropic.Step.zero q5
                                                        let q9 := Tropic.Op.sub q5 q7 q8
                                                        let q10 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => q2 - q7)
                                                                                           (Tropic.fork q5 3 (fun h => q9) fun h => q8))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => q7) fun h => a) (Tropic.fork q5 7 (fun h => b - a)
                                                          (Tropic.fork q5 8 (fun h => b) fun h => Tropic.Op.sub q5 q7 (b - a)))) }
                                                        have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q10 3 q9 15 rfl rfl) _ _ (Tropic.spot_intro q5 q10 4 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q10 5 q7 15 rfl rfl)
                                                          (Tropic.Op.subRow q5 q7 q8)
                                                        have q12 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 2 _ 15 rfl rfl) q7 _ (Tropic.spot_intro q5 q10 5 q7 15 rfl rfl) q2 _
                                                          (@Tropic.spot_intro q5 q10 1 q2 15 rfl rfl) (@Tropic.Op.subRow q5 q2 q7))
                                                        have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ q12
                                                        have q14 := Tropic.Lin.ofGood _ _ false q2 false _ _ (Tropic.spot_intro q5 q10 4 q8 15 rfl rfl) rfl
                                                        have q15 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q2 _ q13) (Tropic.Pack.spot (Nat.pow 15 4)) q14
                                                        have q17 := Tropic.spot_intro q5 q10 0 (Tropic.Step.one q5) 15 rfl rfl
                                                        have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q10 _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 7 _ 15 rfl rfl) a _
                                                          (@Tropic.spot_intro q5 q10 6 a 15 rfl rfl) b _ (Tropic.spot_intro q5 q10 8 b 15 rfl rfl) (@Tropic.Op.subRow q5 b a))) _ (@Tropic.Lin.rzPlus q5 q10 _ (@Tropic.Lin.radd q5 q10 _ _
                                                          (@Tropic.spot_intro q5 q10 9 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 7 _ 15 rfl rfl) q7 _ (Tropic.spot_intro q5 q10 5 q7 15 rfl rfl) (@Tropic.Op.subRow q5 q7 _)) _
                                                          (Tropic.Lin.rzNeg _ _ _ q11))
                                                        have q20 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q8)
                                                        have q21 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q5 q10 4 q8 15 rfl rfl) q20
                                                        have q22 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q19) (Tropic.Pack.spot (Nat.pow 15 4)) q21
                                                        have q56 := @Iff.mp _ (¬Tropic.Cmp q5 (v G) (Tropic.Step.one q5) (q2 - q7)) (@Iff.refl _) (line_mass_approx ma mb)
                                                        have q59 := Tropic.checked q5 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 15 1)))))) 15 rfl rfl
                                                        have q61 := fun (q1 : ¬Mod G q2) => have q24 := (Tropic.Step.cmp_z q5 (v G) q2 (Tropic.Step.one q5) q1 :); have q49 := (fun (q16 : Tropic.Cmp q5 q6 q2 q9) => have q29 := (fun
                                                          (q23 : Tropic.Promo q5 false q9 a) => have q25 := (Tropic.Step.cmp_link _ q6 _ _ (Tropic.Step.promo_cmp _ _ _ _ q23) (Tropic.Step.cmp_link _ _ _ _ q16 q24) :);
                                                          have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q10 6 a 15 rfl rfl) _ _ q17 ma q25 (Tropic.Mag.rootMark q5 (v G)) :); have q27 := (Tropic.Mag.plus _ _ _ _ q26 _
                                                          (@Tropic.Mag.plus q5 q10 _ _ (@Tropic.Mag.weak q5 q10 _ q6 q2 _ (Tropic.spot_intro q5 q10 1 q2 15 rfl rfl) q9 _ (Tropic.spot_intro q5 q10 3 q9 15 rfl rfl) q16 q24
                                                          (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q10 _ q6 q9 _ (Tropic.spot_intro q5 q10 3 q9 15 rfl rfl) a _ (Tropic.spot_intro q5 q10 6 a 15 rfl rfl)
                                                          (Tropic.Step.promo_cmp _ _ _ _ q23) (Tropic.Step.cmp_link _ _ _ _ q16 q24) (@Tropic.Mag.twoMark q5 _))) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _
                                                          (Tropic.spot_intro q5 q10 1 q2 15 rfl rfl) q1 (@Tropic.Step.cmp_z q5 _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@line_mass_approx G a b ma mb))) _ q27
                                                          (@Tropic.checked q5 q10 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q28 :) :); have q30 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q10 6 a 15 rfl rfl) q29 :);
                                                          have q34 := (fun (q32 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q7 (b - a))) => Tropic.Step.cmp_link _ _ _ _ q16 q24 (Tropic.Op.maxComp q5 (b - a) q8 q32) :);
                                                          have q35 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q34) :); have q36 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q5 q10 9 _ 15 rfl rfl) q35 :);
                                                          have q41 := (fun (q39 : Tropic.Good q5 true true q9) => have q40 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxY q5 (b - a) q8) q39 :);
                                                          (Tropic.Step.cmp_link _ _ _ _ q16 q24 q40 :) :); have q43 := (fun (q18 : ¬Tropic.Promo q5 true q9 b) => have q31 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                          (Tropic.spot_intro q5 q10 8 b 15 rfl rfl) q18 :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) q31 (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 15 9))) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 6)) q30 _ q37 :); (Tropic.Lin.finish q5 q10 true q9 true (Tropic.Pack.spot (Nat.pow 15 3))
                                                          (Tropic.spot_intro q5 q10 3 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                          (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                          (Nat.pow 15 9)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                          (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))))) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                          (Nat.pow 15 6)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q38) 0
                                                          (@Tropic.checked q5 q10 _ 15 rfl rfl) q41 :) :); have q44 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q43) :); have q45 := (Tropic.Step.cmp_link _ q6 _ _ q44
                                                          (Tropic.Step.cmp_link _ _ _ _ q16 q24) :); have q46 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q10 8 b 15 rfl rfl) _ _ q17 mb q45 (Tropic.Mag.rootMark q5 (v G)) :);
                                                          have q47 := (Tropic.Mag.plus _ _ _ _ q46 _ (@Tropic.Mag.plus q5 q10 _ _ (@Tropic.Mag.weak q5 q10 _ q6 q2 _ (Tropic.spot_intro q5 q10 1 q2 15 rfl rfl) q9 _
                                                          (Tropic.spot_intro q5 q10 3 q9 15 rfl rfl) q16 q24 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q10 _ q6 q9 _ (Tropic.spot_intro q5 q10 3 q9 15 rfl rfl) b _
                                                          (Tropic.spot_intro q5 q10 8 b 15 rfl rfl) q44 (Tropic.Step.cmp_link _ _ _ _ q16 q24) (@Tropic.Mag.twoMark q5 _))) :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _
                                                          (Tropic.spot_intro q5 q10 1 q2 15 rfl rfl) q1 (@Tropic.Step.cmp_z q5 _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@line_mass_approx G a b ma mb))) _ q47
                                                          (@Tropic.checked q5 q10 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q48 :) :); have q50 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q10 3 q9 15 rfl rfl) q49 :);
                                                          have q54 := (fun (q3 : ¬Tropic.Cmp q5 q6 q2 (q2 - q7)) => have q51 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q5 q10 2 _ 15 rfl rfl) q3 :);
                                                          have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 3)) q50 (Tropic.Pack.spot (Nat.pow 15 2)) q51 :); (Tropic.Lin.finish q5 q10 false q2 false (Tropic.Pack.spot
                                                          (Nat.pow 15 1)) (@Tropic.spot_intro q5 _ 1 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q52) 0 (@Tropic.checked q5 q10 _ 15 rfl rfl) q24 :) :);
                                                          have q55 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) q24 :); have q57 := (Tropic.Mag.strong _ _ (v G) _ _ _ (Tropic.spot_intro q5 q10 2
                                                          (q2 - q7) 15 rfl rfl) _ _ q17 q56 q55 :); have q58 := (Tropic.Mag.plus _ _ _ _ q57 _ (@Tropic.Mag.weak q5 q10 _ q6 q2 _ (Tropic.spot_intro q5 q10 1 q2 15 rfl rfl) _ _
                                                          (Tropic.spot_intro q5 q10 2 (q2 - q7) 15 rfl rfl) (Classical.byContradiction q54) q24 (@Tropic.Mag.twoMark q5 _)) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _
                                                          (Tropic.spot_intro q5 q10 1 q2 15 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q56) _ q58 q59 :); (Tropic.Mag.finish _ _ q60 :)
                                                        exact Classical.byContradiction q61)⟩

set_option maxHeartbeats 4000000 in
instance (ma mb) : SlimSupport (G.line a b ma mb) := by
  rw [slim_iff]
  have : (HFinset.card (supp (G.line a b ma mb)) : ℝˢ) * horizonH⁻¹ ≤ mass (G.line a b ma mb) := by
    change _ * G.mesh ≤ _
    unfold line
    (suffices q0 : ∀ (capture : ℝ), ∀ (x9 : 0 < capture), ∀ {x10 : ℝ}, ∀ {x11 : ℝ}, @LE.le ℝ _ (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Finset.card ℝ (@FMeasure.supp ℝ (@Mesh.measure capture (tickMeasure._proof_1
       ⟨⟨⟨⟨PUnit.unit, capture⟩, x9⟩, x10⟩, x11⟩) x10 x11)))) capture) (@FMeasure.mass ℝ (@Mesh.measure capture (tickMeasure._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, x9⟩, x10⟩, x11⟩) x10 x11)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed ℝ
        let q5 := mesh G
        have q16 := And.left (mesh_spec G)
        let q17 := tickMeasure q16 a b
        let q18 := supp q17
        let q19 := HFinset.card q18
        let q20 : (Hy ℝ) := hnatCast q19
        let q35 := Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q4 Transfer.Prog.empty q5
        have q47 := fun (q22 : ShelfModel.Stage) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q22) (@Transfer.tr_std q22 ℝ 0) :); have q45 := (fun (q23 : ShelfModel.Sample → ℝ)
          (q24 : Rep q22 q5 q23) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q5 _ q23 q25 q24 :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q26 :); have q44 := (fun (q28 : Reidx q22)
          (q29 : ∀ (i : ShelfModel.Sample), 0 < q23 (q28.run i)) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q5 _ (fun i => q23 (q28.run i)) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q24 q28) :);
          have q36 := (@Transfer.Prog.models_assumeProof q28.stage ((_ : PUnit.{1}) × ℝ) (fun ρ => 0 < ρ.2) _ q35 q16 (fun i => ⟨PUnit.unit, q23 (q28.run i)⟩) q29 q34 :); have q42 := (fun (q30 : ShelfModel.Sample → ℝ)
          (q31 : Rep q28.stage a q30) => have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q30 q36 q31 :); have q40 := (fun (q32 : ShelfModel.Sample → ℝ) (q33 : Rep q28.stage b q32) => have q38 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q4 _ b _ q32 q37 q33 :); have q39 := (Transfer.Prog.fits _ (fun ρ => FMeasure ℝ) (fun ρ => Mesh.measure ρ.1.1.2 ρ.1.2 ρ.2) _ (HMeasure q4) _ q38 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q28.stage) (@Transfer.tr_std q28.stage Type ℝ))) :); (Transfer.doneBase q28.stage _ q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28.stage Type ℝ) q40 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28.stage Type ℝ) q42 :) :); (Transfer.dischargeProof _ _ _ q16 _ q27 q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 Type ℝ) q45 :)
        let q53 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4
        have q78 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q76 := (fun (q2 : ShelfModel.Sample → ℝ)
          (q3 : Rep q1 q5 q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q5 _ q2 q6 q3 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q74 := (fun (q9 : Reidx q1)
          (q10 : ∀ (i : ShelfModel.Sample), 0 < q2 (q9.run i)) => let q11 := (q9.stage :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q11)
          (@Transfer.tr_std q11 Type ℝ) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q5 _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q11) (Rep.reidx q3 q9) :); have q49 := (@Transfer.Prog.models_assumeProof q11
          ((_ : PUnit.{1}) × ℝ) (fun ρ => 0 < ρ.2) _ q35 q16 (fun i => ⟨PUnit.unit, q2 (q9.run i)⟩) q10 q48 :); have q72 := (fun (q12 : ShelfModel.Sample → ℝ) (q13 : Rep q11 a q12) => have q50 := (@Transfer.Prog.models_push q11
          ({ ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) (fun ρ => ℝ) q4 (Transfer.Prog.assumeProof ((_ : PUnit.{1}) × ℝ) (fun ρ => 0 < ρ.2) (0 < q5) q35 q16) a (fun i => ⟨⟨PUnit.unit, q2 (q9.run i)⟩, q10 i⟩) q12 q49 q13 :);
          have q70 := (fun (q14 : ShelfModel.Sample → ℝ) (q15 : Rep q11 b q14) => have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _ q14 q50 q15 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q47) _ q51 :); have q54 := (@Transfer.Prog.models_push q11 ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure q4) q53 q17 (fun i => ⟨PUnit.unit, ℝ⟩) (fun (i : ShelfModel.Sample) => Mesh.measure
          (e := q2 (q9.run i)) (Sigma.mk (β := fun (ρ : (_ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) => ℝ) ⟨Sigma.mk
          (β := fun (ρ : PUnit.{1}) => ℝ) PUnit.unit (q2 (q9.run i)), q10 i⟩ (q12 i)) (q14 i)).1.1.2 (q12 i) (q14 i)) q21 q52 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@supp._proof_1 q4 q17) _ q54 :);
          have q56 := (@Transfer.Prog.models_push q11 ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset q4) q53 q18 (fun i => ⟨PUnit.unit, ℝ⟩) (fun (i : ShelfModel.Sample) => FMeasure.supp (Mesh.measure (e := q2 (q9.run i)) (Sigma.mk
          (β := fun (ρ : (_ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) => ℝ) ⟨Sigma.mk (β := fun (ρ : PUnit.{1}) =>
          ℝ) PUnit.unit (q2 (q9.run i)), q10 i⟩ (q12 i)) (q14 i)).1.1.2 (q12 i) (q14 i))) q21 q55 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 q4 q18) _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ =>
          ℕ) (fixed ℕ) _ q19 _ (fun (i : ShelfModel.Sample) => Finset.card (FMeasure.supp (Mesh.measure (e := q2 (q9.run i)) (Sigma.mk (β := fun (ρ : (_ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × ℝ) => ℝ) (Sigma.mk
          (β := fun (ρ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) => ℝ) (⟨Sigma.mk (β := fun (ρ : PUnit.{1}) => ℝ) PUnit.unit (q2 (q9.run i)), q10 i⟩ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 })
          (q12 i)) (q14 i)).1.1.2 (q12 i) (q14 i)))) (@Transfer.Prog.models_empty q11) q57 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q19) _ q58 :); have q60 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q4 _ q20 _ (fun (i : ShelfModel.Sample) => Nat.cast (Finset.card (FMeasure.supp (Mesh.measure (e := q2 (q9.run i)) (Sigma.mk (β := fun (ρ : (_ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × ℝ) => ℝ)
          (Sigma.mk (β := fun (ρ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) => ℝ) (⟨Sigma.mk (β := fun (ρ : PUnit.{1}) => ℝ) PUnit.unit (q2
          (q9.run i)), q10 i⟩ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) (q12 i)) (q14 i)).1.1.2 (q12 i) (q14 i))))) (@Transfer.Prog.models_empty q11) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q4 _ q5 _ (fun i => q2 (q9.run i)) q60 (Rep.reidx q3 q9) :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q20 q5) _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _
          (q20 * q5) _ (fun (i : ShelfModel.Sample) => Nat.cast (Finset.card (FMeasure.supp (Mesh.measure (e := q2 (q9.run i)) (Sigma.mk (β := fun (ρ : (_ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × ℝ) => ℝ) (Sigma.mk
          (β := fun (ρ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) => ℝ) (⟨Sigma.mk (β := fun (ρ : PUnit.{1}) => ℝ) PUnit.unit (q2 (q9.run i)), q10 i⟩ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 })
          (q12 i)) (q14 i)).1.1.2 (q12 i) (q14 i)))) * q2 (q9.run i)) (@Transfer.Prog.models_empty q11) q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@mass._proof_1 q4 q17) _ q54 :); have q65 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q4 _ (mass q17) _ (fun (i : ShelfModel.Sample) => FMeasure.mass (Mesh.measure (e := q2 (q9.run i)) (Sigma.mk (β := fun (ρ : (_ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × ℝ) => ℝ) (Sigma.mk
          (β := fun (ρ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) => ℝ) (⟨Sigma.mk (β := fun (ρ : PUnit.{1}) => ℝ) PUnit.unit (q2 (q9.run i)), q10 i⟩ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 })
          (q12 i)) (q14 i)).1.1.2 (q12 i) (q14 i))) q63 q64 :); have q66 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q65 :); have q68 := (fun (q67 : ShelfModel.Sample) => @q0 _ (q10 q67) (q12 q67) (q14 q67) :);
          (Transfer.doneBase q11 _ (Transfer.finish _ _ q66 q68) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type ℝ) q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type ℝ) q72 :) :);
          (Transfer.dischargeProof _ _ _ (id (And.left (mesh_spec G))) _ q8 q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q76 :)
        exact Transfer.doneClose _ _ q78); clear a b instSlimSupportLine ma mb; intro capture capture a b)
    exact Mesh.measure_card_le _
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast (HFinset.card (supp (line G a b ma mb)))
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q6 := Tropic.Step.zero q4
   let q7 := horizonH⁻¹
   have q8 := Tropic.Step.inv_good q4 horizonH q7 rfl true true
   have q9 := Tropic.Step.inv_good q4 horizonH q7 rfl false false
   have q12 := fun (q5 : Tropic.Good q4 false false horizonH) => have q10 := (Iff.mp q8 (Tropic.Step.of_zero q4 q7 true (Iff.mpr q9 q5)) :);
     (@Iff.mp (0 < horizonH) (¬Tropic.Good q4 true true horizonH) (Tropic.Op.ltNot q4 q6 horizonH) (And.left horizon_inf) q10 :)
   let q13 := Tropic.Step.one q4
   let q14 := q2 * q7
   let q15 := mass (line G a b ma mb)
   let q16 := max (b - a) 0
   let q17 := q15 - q16
   let q18 := Tropic.Op.sub q4 q14 q15
   let q19 := Tropic.Op.sub q4 q16 (b - a)
   let q20 := Tropic.Op.sub q4 q16 q6
   let q21 : (Tropic.Basis q4) := { base := 19, env := Tropic.fork q4 7 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q13) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 horizonH) fun h => horizonH))
                                      (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q7) fun h => q14) (Tropic.fork q4 6 (fun h => q17) fun h => q18))) (Tropic.fork q4 11 (Tropic.fork q4 9 (Tropic.fork q4 8 (fun h => q15) fun h => b - a)
     (Tropic.fork q4 10 (fun h => a) fun h => b)) (Tropic.fork q4 13 (Tropic.fork q4 12 (fun h => q19) fun h => q16) (Tropic.fork q4 14 (fun h => q20) fun h => q6))) }
   have q22 := Tropic.spot_intro q4 q21 2 (Tropic.Step.cost q4 horizonH) 19 rfl rfl
   let q23 := Tropic.Step.two q4
   have q24 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q4 q21 3 horizonH 19 rfl rfl) _ _ q22 (Tropic.Step.cost_lb q4 horizonH) q12 (Tropic.Mag.twoMark q4 horizonH)
   have q25 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q4 q21 3 horizonH 19 rfl rfl) _ _ (Tropic.spot_intro q4 q21 4 q7 19 rfl rfl) rfl q12
   have q26 := Tropic.Mag.ofUnit _ _ horizonH _ q25
   have q27 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro _ _ 2 _ 19 rfl rfl) (@Tropic.Mag.rootMark _ _)) _ (Tropic.Mag.plus _ _ _ _ q24 _ q26)
   have q30 := fun (q28 : Tropic.Good q4 false false q7) => @Iff.mp (0 < horizonH) (¬Tropic.Good q4 true true horizonH) (Tropic.Op.ltNot q4 q6 horizonH) (And.left horizon_inf) (@Iff.mp _ _ q8 (@Tropic.Step.of_zero q4 q7 _ q28))
   have q35 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q21 7 q18 19 rfl rfl) _ _ (Tropic.spot_intro q4 q21 8 q15 19 rfl rfl) _ _ (Tropic.spot_intro q4 q21 5 q14 19 rfl rfl) (Tropic.Op.subRow q4 q14 q15)
   have q36 := Tropic.Lin.rzPlus _ _ _ q35 _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 _ _ (@Tropic.spot_intro q4 q21 9 _ 19 rfl rfl) a _ (@Tropic.spot_intro q4 q21 10 a 19 rfl rfl) b _ (@Tropic.spot_intro q4 q21 11 b 19 rfl rfl)
     (@Tropic.Op.subRow q4 b a)))
   have q37 := Tropic.Lin.rzPlus _ _ _ q36 _ (@Tropic.Lin.rzPlus q4 q21 _ (@Tropic.Lin.radd q4 q21 q19 _ (@Tropic.spot_intro q4 q21 12 q19 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 9 _ 19 rfl rfl) q16 _
     (@Tropic.spot_intro q4 q21 13 q16 19 rfl rfl) (@Tropic.Op.subRow q4 q16 _)) _ (@Tropic.Lin.radd q4 q21 q17 _ (Tropic.spot_intro q4 q21 6 q17 19 rfl rfl) q16 _ (@Tropic.spot_intro q4 q21 13 q16 19 rfl rfl) q15 _
     (Tropic.spot_intro q4 q21 8 q15 19 rfl rfl) (@Tropic.Op.subRow q4 q15 q16)))
   have q39 := @Iff.mp _ (¬Tropic.Cmp q4 (v G) q13 q17) (@Iff.refl _) (line_mass_approx ma mb)
   let q40 := Tropic.Mag.join q4 horizonH (v G)
   have q41 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q4 q21 3 horizonH 19 rfl rfl) _ _ q22 (Tropic.Step.cost_lb q4 horizonH) q12 (Tropic.Mag.twoMark q4 q40)
   have q43 := Tropic.Mag.rightMark q4 q40 horizonH (v G) (Tropic.Mag.rootMark q4 q40)
   have q48 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q21 0 q13 19 rfl rfl)
   have q49 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q40 _ q48) _ (@Tropic.Mag.plus q4 q21 q40 _ (@Tropic.Mag.marked q4 q21 q40 _ _ q22 (@Tropic.Mag.leftMark q4 q40 _ _ (Tropic.Mag.rootMark q4 q40))) _ q41)
   have q50 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 0 q13 19 rfl rfl) _ _ (Tropic.spot_intro q4 q21 3 horizonH 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@below G)) (Tropic.Step.cmp_z _ _ _ _ q39) _ q49
     (@Tropic.checked q4 q21 _ 19 rfl rfl)
   have q55 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q40)
   have q66 := @Iff.mp _ (Tropic.Good q4 true true q18) (Tropic.Op.leSub q4 q14 q15) this
   have q67 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q4 q21 7 q18 19 rfl rfl) q66
   have q70 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q21 9 (b - a) 19 rfl rfl) _ _ (Tropic.spot_intro q4 q21 10 a 19 rfl rfl) _ _ (Tropic.spot_intro q4 q21 11 b 19 rfl rfl) (Tropic.Op.subRow q4 b a)
   have q71 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q21 14 q20 19 rfl rfl) _ _ (Tropic.spot_intro q4 q21 15 q6 19 rfl rfl) _ _ (Tropic.spot_intro q4 q21 13 q16 19 rfl rfl) (Tropic.Op.subRow q4 q16 q6)
   have q72 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 q19 _ (Tropic.spot_intro q4 q21 12 q19 19 rfl rfl) _ _ (Tropic.spot_intro q4 q21 9 (b - a) 19 rfl rfl) q16 _
     (@Tropic.spot_intro q4 q21 13 q16 19 rfl rfl) (@Tropic.Op.subRow q4 q16 _))) _ q71
   have q73 := Tropic.Lin.ofZero _ _ true q19 _ (Tropic.Lin.rzPlus _ _ _ q70 _ q72)
   have q74 := Tropic.Step.of_zero _ _ true (@Eq.refl (Obj.El (fixed ℝ)) q6)
   have q75 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q4 q21 15 q6 19 rfl rfl) q74
   have q76 := Tropic.Lin.plus _ _ _ _ _ q73 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))) q75
   have q109 := trop_hnatCast (HFinset.card (supp (line G a b ma mb)))
   have q112 := fun (q110 : ¬Tropic.Good q4 true false q7) => @Iff.mp (0 < horizonH) (¬Tropic.Good q4 true true horizonH) (Tropic.Op.ltNot q4 q6 horizonH) (And.left horizon_inf) (@Iff.mp _ _ q8 (@Tropic.Step.sign_cover q4 q7 q110))
   have q113 := Tropic.Step.prod_sign q4 q2 q7 q14 rfl false false q109 (Classical.byContradiction q112)
   have q122 := Tropic.checked q4 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))))) 19 rfl rfl
   have q124 := fun (q1 : ¬Grow horizonH q2 1) => have q31 := (Tropic.Step.prod_nz q4 q2 q7 q14 rfl (Tropic.Step.cmp_z q4 horizonH q2 q13 q1) q30 :); have q32 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q21 1 q2 19 rfl rfl) _ _
     (Tropic.spot_intro q4 q21 4 q7 19 rfl rfl) _ _ (Tropic.spot_intro q4 q21 5 q14 19 rfl rfl) rfl q31 :); have q33 := (Tropic.Mag.ofUnit _ _ horizonH _ (Tropic.Mag.negUnit _ _ _ q32) :); have q52 := (fun
     (q38 : Tropic.Promo q4 false q14 a) => have q42 := (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.promo_cmp _ _ _ _ q38) q31 :); have q44 := (Tropic.Mag.weak q4 q21 q40 (v G) a (Tropic.Pack.spot (Nat.pow 19 10))
     (Tropic.spot_intro q4 q21 10 a 19 rfl rfl) q13 (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q4 q21 0 q13 19 rfl rfl) ma q42 q43 :); have q45 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 q21 _ _ _ q22
     (@Tropic.Mag.leftMark q4 _ _ _ (@Tropic.Mag.rootMark q4 _))) _ (Tropic.Mag.plus _ _ _ _ q41 _ q44) :); have q46 := (Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.plus q4 q21 q40 _ (@Tropic.Mag.ofUnit q4 q21 q40 _ q25) _
     (@Tropic.Mag.plus q4 q21 q40 _ (@Tropic.Mag.ofUnit q4 q21 q40 _ (Tropic.Mag.negUnit _ _ _ q32)) _ (@Tropic.Mag.weak q4 q21 q40 q23 q14 _ (Tropic.spot_intro q4 q21 5 q14 19 rfl rfl) a _ (Tropic.spot_intro q4 q21 10 a 19 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q38) q31 (Tropic.Mag.twoMark q4 q40)))) :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 0 q13 19 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q2 19 rfl rfl) q1
     (Tropic.Step.cmp_z _ _ _ _ q39) _ q46 (@Tropic.checked q4 q21 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q47 q50) :) :); have q53 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q4 q21 10 a 19 rfl rfl) q52 :); have q62 := (fun (q54 : Tropic.Promo q4 true q14 b) => have q56 := (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.promo_cmp _ _ _ _ q54) q31 :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q21 11 b 19 rfl rfl) _ _ (Tropic.spot_intro q4 q21 0 q13 19 rfl rfl) mb q56 q43 :); have q58 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q22 q55) _ (Tropic.Mag.plus _ _ _ _ q41 _ q57) :);
     have q59 := (Tropic.Mag.plus _ _ _ _ q58 _ (@Tropic.Mag.plus q4 q21 q40 _ (@Tropic.Mag.ofUnit q4 q21 q40 _ q25) _ (@Tropic.Mag.plus q4 q21 q40 _ (@Tropic.Mag.ofUnit q4 q21 q40 _ (Tropic.Mag.negUnit _ _ _ q32)) _
     (@Tropic.Mag.weak q4 q21 q40 q23 q14 _ (Tropic.spot_intro q4 q21 5 q14 19 rfl rfl) b _ (Tropic.spot_intro q4 q21 11 b 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q54) q31 (Tropic.Mag.twoMark q4 q40)))) :);
     have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 0 q13 19 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q2 19 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q39) _ q59 (@Tropic.checked q4 q21 _ 19 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q60 q50) :) :); have q63 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q21 11 b 19 rfl rfl) q62 :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 19 10)) q53 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) q63 :); have q65 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q37) _ q64 :); have q103 := (fun (q68 : Tropic.Cmp q4 q23 q14 q19) =>
     have q84 := (fun (q77 : Tropic.Promo q4 true q19 a) => have q78 := (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.promo_cmp _ _ _ _ q77) (Tropic.Step.cmp_link _ _ _ _ q68 q31) :); have q79 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q21 10 a 19 rfl rfl) _ _ (Tropic.spot_intro q4 q21 0 q13 19 rfl rfl) ma q78 q43 :); have q80 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q22 q55) _ (Tropic.Mag.plus _ _ _ _ q41 _ q79) :);
     have q81 := (Tropic.Mag.plus _ _ _ _ q80 _ (@Tropic.Mag.plus q4 q21 q40 _ (@Tropic.Mag.plus q4 q21 q40 _ (@Tropic.Mag.ofUnit q4 q21 q40 _ q25) _ (@Tropic.Mag.ofUnit q4 q21 q40 _ (Tropic.Mag.negUnit _ _ _ q32))) _
     (@Tropic.Mag.plus q4 q21 q40 _ (@Tropic.Mag.weak q4 q21 q40 q23 q14 _ (Tropic.spot_intro q4 q21 5 q14 19 rfl rfl) q19 _ (Tropic.spot_intro q4 q21 12 q19 19 rfl rfl) q68 q31 (Tropic.Mag.twoMark q4 q40)) _
     (@Tropic.Mag.weak q4 q21 q40 q23 q19 _ (Tropic.spot_intro q4 q21 12 q19 19 rfl rfl) a _ (Tropic.spot_intro q4 q21 10 a 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q77) (Tropic.Step.cmp_link _ _ _ _ q68 q31)
     (Tropic.Mag.twoMark q4 q40)))) :); have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 0 q13 19 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q2 19 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q39) _ q81
     (@Tropic.checked q4 q21 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q82 q50) :) :); have q85 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q21 10 a 19 rfl rfl) q84 :);
     have q87 := (Tropic.Op.maxComp q4 (b - a) q6 (Tropic.Step.cmp_link _ _ _ _ q68 q31) :); have q88 := (Tropic.Lin.ofGood q4 q21 true q19 true q20 (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.spot_intro q4 q21 14 q20 19 rfl rfl)
     (Tropic.Step.of_zero _ q20 true q87) :); have q93 := (fun (q91 : Tropic.Good q4 true true q19) => have q92 := (Tropic.Step.sign_zero _ q19 (Tropic.Op.maxX q4 (b - a) q6) q91 :); (Tropic.Step.cmp_link _ _ _ _ q68 q31 q92 :) :);
     have q95 := (fun (q69 : ¬Tropic.Promo q4 false q19 b) => have q86 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q21 11 b 19 rfl rfl) q69 :); have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 11)) q86
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) q88 :); have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) q85 _ q89 :); (Tropic.Lin.finish q4 q21 true q19 true (Tropic.Pack.spot
     (Nat.pow 19 12)) (Tropic.spot_intro q4 q21 12 q19 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 10)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13)))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))))))
     (Tropic.Lin.plus _ _ _ _ _ q76 _ q90) 0 (@Tropic.checked q4 q21 _ 19 rfl rfl) q93 :) :); have q96 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q95) :); have q97 := (Tropic.Step.cmp_link _ q23 _ _ q96
     (Tropic.Step.cmp_link _ _ _ _ q68 q31) :); have q98 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 11 b 19 rfl rfl) _ _ (Tropic.spot_intro q4 q21 0 q13 19 rfl rfl) mb q97 q43 :); have q99 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.marked _ _ _ _ _ q22 q55) _ (Tropic.Mag.plus _ _ _ _ q41 _ q98) :); have q100 := (Tropic.Mag.plus _ _ _ _ q99 _ (@Tropic.Mag.plus q4 q21 q40 _ (@Tropic.Mag.plus q4 q21 q40 _ (@Tropic.Mag.ofUnit q4 q21 q40 _ q25) _
     (@Tropic.Mag.ofUnit q4 q21 q40 _ (Tropic.Mag.negUnit _ _ _ q32))) _ (@Tropic.Mag.plus q4 q21 q40 _ (@Tropic.Mag.weak q4 q21 q40 q23 q14 _ (Tropic.spot_intro q4 q21 5 q14 19 rfl rfl) q19 _
     (Tropic.spot_intro q4 q21 12 q19 19 rfl rfl) q68 q31 (Tropic.Mag.twoMark q4 q40)) _ (@Tropic.Mag.weak q4 q21 q40 q23 q19 _ (Tropic.spot_intro q4 q21 12 q19 19 rfl rfl) b _ (Tropic.spot_intro q4 q21 11 b 19 rfl rfl) q96
     (Tropic.Step.cmp_link _ _ _ _ q68 q31) (Tropic.Mag.twoMark q4 q40)))) :); have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 0 q13 19 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q2 19 rfl rfl) q1
     (Tropic.Step.cmp_z _ _ _ _ q39) _ q100 (@Tropic.checked q4 q21 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q101 q50) :) :); have q104 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q4 q21 12 q19 19 rfl rfl) q103 :); have q115 := (fun (q108 : Tropic.Good q4 true true q14) => Tropic.Step.prod_nz q4 q2 q7 q14 rfl (Tropic.Step.cmp_z q4 horizonH q2 q13 q1) q30
     (Tropic.Step.sign_zero _ _ q113 q108) :); have q117 := (fun (q34 : ¬Tropic.Promo q4 true q14 q17) => have q105 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q21 6 q17 19 rfl rfl) q34 :);
     have q106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) q104 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q105 :); have q107 := (Tropic.Lin.plus q4 q21 true q14 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 7))) q67 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) q106 :); (Tropic.Lin.finish q4 q21 true q14 true (Tropic.Pack.spot
     (Nat.pow 19 5)) (Tropic.spot_intro q4 q21 5 q14 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot
     (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))))
     (Tropic.Lin.plus _ _ _ _ _ q65 _ q107) 0 (@Tropic.checked q4 q21 _ 19 rfl rfl) q115 :) :); have q118 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q117) :); have q119 := (Tropic.Mag.strong _ _ horizonH _ _ _
     (Tropic.spot_intro q4 q21 6 q17 19 rfl rfl) _ _ (Tropic.spot_intro q4 q21 0 q13 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@line_mass_approx G a b ma mb)) (Tropic.Step.cmp_link _ q23 _ _ q118 q31) :);
     have q120 := (Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q4 q21 5 q14 19 rfl rfl) _ _ (Tropic.spot_intro q4 q21 6 q17 19 rfl rfl) q118 q31 (Tropic.Mag.twoMark q4 horizonH) :); have q121 := (Tropic.Mag.plus _ _ _ _ q33 _
     (Tropic.Mag.plus _ _ _ _ q119 _ q120) :); have q123 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 0 q13 19 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q2 19 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q39) _
     (Tropic.Mag.plus _ _ _ _ q27 _ q121) q122 :); (Tropic.Mag.finish _ _ q123 :)
   exact Classical.byContradiction q124)

set_option maxHeartbeats 4000000 in
theorem res_line_mass (ma mb) :
    G.res (mass (G.line a b ma mb)) = max (G.res b-G.res a) 0 := by (set_option backward.isDefEq.respectTransparency false in
                                                                     let q2 := mass (line G a b ma mb)
                                                                     let q3 := max (res G b - res G a) 0
                                                                     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                     let q7 := R.val (res G b) - R.val (res G a)
                                                                     let q8 := a - R.val (res G a)
                                                                     let q9 := Tropic.Step.one q6
                                                                     let q10 := R.val (res G q2)
                                                                     let q11 := @max (Obj.El (fixed ℝ)) _ (R.val (res G b - res G a)) (@R.val G 0)
                                                                     let q12 := Tropic.Op.sub q6 q10 q11
                                                                     let q13 := b - R.val (res G b)
                                                                     let q14 := max (b - a) 0
                                                                     let q15 := Tropic.Op.sub q6 q14 (b - a)
                                                                     let q16 := Tropic.Step.zero q6
                                                                     let q17 := Tropic.Op.sub q6 q14 q16
                                                                     let q18 := Tropic.Op.sub q6 q11 q7
                                                                     let q19 := Tropic.Op.sub q6 q11 q16
                                                                     let q20 := q2 - q10
                                                                     let q21 := q2 - q14
                                                                     let q22 : (Tropic.Basis q6) := { base := 35, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q9) (Tropic.fork q6 2
                                                                                                        (fun h => q12) (Tropic.fork q6 3 (fun h => q11) fun h => q7))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => R.val (res G a)) fun h =>
                                                                                                        R.val (res G b)) (Tropic.fork q6 7 (fun h => q13) (Tropic.fork q6 8 (fun h => b) fun h => a)))) (Tropic.fork q6 14 (Tropic.fork q6 11
                                                                       (Tropic.fork q6 10 (fun h => b - a) fun h => q15) (Tropic.fork q6 12 (fun h => q14) (Tropic.fork q6 13 (fun h => q17) fun h => q16))) (Tropic.fork q6 17
                                                                       (Tropic.fork q6 15 (fun h => q18) (Tropic.fork q6 16 (fun h => q19) fun h => q10)) (Tropic.fork q6 18 (fun h => q20) (Tropic.fork q6 19 (fun h => q2) fun h => q21)))) }
                                                                     have q23 := Tropic.spot_intro q6 q22 6 (R.val (res G b)) 35 rfl rfl
                                                                     have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q22 7 q13 35 rfl rfl) _ _ q23 _ _ (Tropic.spot_intro q6 q22 8 b 35 rfl rfl) (Tropic.Op.subRow q6 b (R.val
                                                                       (res G b)))
                                                                     have q25 := Tropic.spot_intro q6 q22 5 (R.val (res G a)) 35 rfl rfl
                                                                     have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q22 0 q8 35 rfl rfl) _ _ q25 _ _ (Tropic.spot_intro q6 q22 9 a 35 rfl rfl) (Tropic.Op.subRow q6 a (R.val
                                                                       (res G a)))
                                                                     have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q24) _ q26
                                                                     have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ q7 _ (@Tropic.spot_intro q6 _ 4 q7 35 rfl rfl) _ _
                                                                       (@Tropic.spot_intro q6 _ 5 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 6 _ 35 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ q27
                                                                     have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q22 10 (b - a) 35 rfl rfl) _ _ (Tropic.spot_intro q6 q22 9 a 35 rfl rfl) _ _
                                                                       (Tropic.spot_intro q6 q22 8 b 35 rfl rfl) (Tropic.Op.subRow q6 b a)
                                                                     have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q22 13 q17 35 rfl rfl) _ _ (Tropic.spot_intro q6 q22 14 q16 35 rfl rfl) _ _
                                                                       (Tropic.spot_intro q6 q22 12 q14 35 rfl rfl) (Tropic.Op.subRow q6 q14 q16)
                                                                     have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.radd q6 q22 q15 _ (@Tropic.spot_intro q6 q22 11 q15 35 rfl rfl) _ _
                                                                       (Tropic.spot_intro q6 q22 10 (b - a) 35 rfl rfl) q14 _ (@Tropic.spot_intro q6 q22 12 q14 35 rfl rfl) (@Tropic.Op.subRow q6 q14 _))) _ q30
                                                                     have q32 := Tropic.Lin.rzPlus _ _ _ q28 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q31)
                                                                     have q33 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q16)
                                                                     have q34 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q22 14 q16 35 rfl rfl) q33
                                                                     let q37 := Tropic.Step.two q6
                                                                     have q39 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.radd q6 q22 q18 _ (@Tropic.spot_intro q6 q22 15 q18 35 rfl rfl) q7 _
                                                                       (@Tropic.spot_intro q6 q22 4 q7 35 rfl rfl) q11 _ (Tropic.spot_intro q6 q22 3 q11 35 rfl rfl) (@Tropic.Op.subRow q6 q11 q7)))
                                                                     have q42 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.radd q6 q22 q19 _ (Tropic.spot_intro q6 q22 16 q19 35 rfl rfl) q16 _
                                                                       (Tropic.spot_intro q6 q22 14 q16 35 rfl rfl) q11 _ (Tropic.spot_intro q6 q22 3 q11 35 rfl rfl) (@Tropic.Op.subRow q6 q11 q16)))
                                                                     have q43 := Tropic.Lin.ofGood _ _ false q11 false _ _ (Tropic.spot_intro q6 q22 14 q16 35 rfl rfl) rfl
                                                                     have q49 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q22 18 q20 35 rfl rfl) _ _ (Tropic.spot_intro q6 q22 17 q10 35 rfl rfl) _ _
                                                                       (Tropic.spot_intro q6 q22 19 q2 35 rfl rfl) (Tropic.Op.subRow q6 q2 q10)
                                                                     have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q22 _ q30) _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.radd q6 q22 q21 _
                                                                       (@Tropic.spot_intro q6 q22 20 q21 35 rfl rfl) q14 _ (Tropic.spot_intro q6 q22 12 q14 35 rfl rfl) q2 _ (Tropic.spot_intro q6 q22 19 q2 35 rfl rfl)
                                                                       (@Tropic.Op.subRow q6 q2 q14)))
                                                                     have q51 := Tropic.Lin.ofZero _ _ false q10 _ (Tropic.Lin.rzPlus _ _ _ q49 _ q50)
                                                                     have q52 := Tropic.Lin.ofGood _ _ false q10 false _ _ (Tropic.spot_intro q6 q22 14 q16 35 rfl rfl) rfl
                                                                     have q53 := Tropic.Lin.plus _ _ _ _ _ q51 (Tropic.Pack.spot (Nat.pow 35 14)) q52
                                                                     have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.radd q6 q22 q15 _ (@Tropic.spot_intro q6 q22 11 q15 35 rfl rfl) _ _
                                                                       (Tropic.spot_intro q6 q22 10 (b - a) 35 rfl rfl) q14 _ (Tropic.spot_intro q6 q22 12 q14 35 rfl rfl) (@Tropic.Op.subRow q6 q14 _))) _ (@Tropic.Lin.rzNeg q6 q22 _
                                                                       (@Tropic.Lin.radd q6 q22 q21 _ (@Tropic.spot_intro q6 q22 20 q21 35 rfl rfl) q14 _ (Tropic.spot_intro q6 q22 12 q14 35 rfl rfl) q2 _
                                                                       (Tropic.spot_intro q6 q22 19 q2 35 rfl rfl) (@Tropic.Op.subRow q6 q2 q14)))
                                                                     have q57 := Tropic.Lin.rzPlus _ _ _ q28 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q56)
                                                                     have q59 := @Iff.mp _ (¬Tropic.Cmp q6 (v G) q9 q21) (@Iff.refl _) (line_mass_approx ma mb)
                                                                     have q90 := Tropic.Lin.ofGood _ _ false q2 false _ _ (Tropic.spot_intro q6 q22 14 q16 35 rfl rfl) rfl
                                                                     have q91 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q22 _ q2 _ q50) (Tropic.Pack.spot (Nat.pow 35 14)) q90
                                                                     have q100 := fun (q55 : ¬Tropic.Cmp q6 (v G) q2 q9) => have q64 := (fun (q58 : Tropic.Cmp q6 q37 q2 q7) => have q60 := (Tropic.Step.cmp_link _ _ _ _ q58
                                                                       (Tropic.Step.cmp_z _ _ _ _ q55) :); have q61 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q22 4 q7 35 rfl rfl) _ _ (Tropic.spot_intro q6 q22 1 q9 35 rfl rfl)
                                                                       (@R.mod G (res G b - res G a)) q60 (Tropic.Mag.rootMark q6 (v G)) :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q22 19 q2 35 rfl rfl) _ _
                                                                       (Tropic.spot_intro q6 q22 4 q7 35 rfl rfl) q58 (Tropic.Step.cmp_z _ _ _ _ q55) (Tropic.Mag.twoMark q6 (v G)) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                       (Tropic.spot_intro q6 q22 1 q9 35 rfl rfl) _ _ (Tropic.spot_intro q6 q22 19 q2 35 rfl rfl) q55 (Tropic.Step.cmp_z _ _ _ _ q59) _ (Tropic.Mag.plus _ _ _ _ q61 _ q62)
                                                                       (@Tropic.checked q6 q22 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :) :); have q65 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                       (Tropic.spot_intro q6 q22 4 q7 35 rfl rfl) q64 :); have q71 := (fun (q66 : Tropic.Cmp q6 q37 q2 q13) => have q67 := (Tropic.Step.cmp_link _ _ _ _ q66
                                                                       (Tropic.Step.cmp_z _ _ _ _ q55) :); have q68 := (Tropic.Mag.strong _ _ (v G) _ _ _ (Tropic.spot_intro q6 q22 7 q13 35 rfl rfl) _ _
                                                                       (Tropic.spot_intro q6 q22 1 q9 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@res_approx G b) mb)) q67 :); have q69 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                       (Tropic.spot_intro q6 q22 19 q2 35 rfl rfl) _ _ (Tropic.spot_intro q6 q22 7 q13 35 rfl rfl) q66 (Tropic.Step.cmp_z _ _ _ _ q55) (Tropic.Mag.twoMark q6 (v G)) :);
                                                                       have q70 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 1 q9 35 rfl rfl) _ _ (Tropic.spot_intro q6 q22 19 q2 35 rfl rfl) q55
                                                                       (Tropic.Step.cmp_z _ _ _ _ q59) _ (Tropic.Mag.plus _ _ _ _ q68 _ q69) (@Tropic.checked q6 q22 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q70 :) :);
                                                                       have q72 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q22 7 q13 35 rfl rfl) q71 :); have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                       (Nat.pow 35 4)) q65 (Tropic.Pack.spot (Nat.pow 35 7)) q72 :); have q74 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q2 _ q57) _ q73 :); have q80 := (fun
                                                                       (q75 : Tropic.Cmp q6 q37 q2 q8) => have q76 := (Tropic.Step.cmp_link _ _ _ _ q75 (Tropic.Step.cmp_z _ _ _ _ q55) :); have q77 := (Tropic.Mag.strong _ _ (v G) _ _ _
                                                                       (Tropic.spot_intro q6 q22 0 q8 35 rfl rfl) _ _ (Tropic.spot_intro q6 q22 1 q9 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _
                                                                       (@res_approx G a) ma)) q76 :); have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q22 19 q2 35 rfl rfl) _ _ (Tropic.spot_intro q6 q22 0 q8 35 rfl rfl) q75
                                                                       (Tropic.Step.cmp_z _ _ _ _ q55) (Tropic.Mag.twoMark q6 (v G)) :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 1 q9 35 rfl rfl) _ _
                                                                       (Tropic.spot_intro q6 q22 19 q2 35 rfl rfl) q55 (Tropic.Step.cmp_z _ _ _ _ q59) _ (Tropic.Mag.plus _ _ _ _ q77 _ q78) (@Tropic.checked q6 q22 _ 35 rfl rfl) :);
                                                                       (Tropic.Mag.finish _ _ q79 :) :); have q81 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q22 0 q8 35 rfl rfl) q80 :); have q87 := (fun
                                                                       (q85 : Tropic.Cmp q6 q37 q2 q21) => have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 1 q9 35 rfl rfl) _ _
                                                                       (Tropic.spot_intro q6 q22 19 q2 35 rfl rfl) q55 (Tropic.Step.cmp_z _ _ _ _ q59) _ (@Tropic.Mag.plus q6 q22 _ _ (@Tropic.Mag.strong q6 q22 _ _ q21 _
                                                                       (Tropic.spot_intro q6 q22 20 q21 35 rfl rfl) q9 _ (Tropic.spot_intro q6 q22 1 q9 35 rfl rfl) q59 (@Tropic.Step.cmp_link q6 q37 q2 q21 q85
                                                                       (Tropic.Step.cmp_z _ _ _ _ q55))) _ (@Tropic.Mag.weak q6 q22 _ q37 q2 _ (Tropic.spot_intro q6 q22 19 q2 35 rfl rfl) q21 _
                                                                       (Tropic.spot_intro q6 q22 20 q21 35 rfl rfl) q85 (Tropic.Step.cmp_z _ _ _ _ q55) (Tropic.Mag.twoMark q6 (v G)))) (@Tropic.checked q6 q22 _ 35 rfl rfl) :);
                                                                       (Tropic.Mag.finish _ _ q86 :) :); have q88 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q22 20 q21 35 rfl rfl) q87 :); have q93 := (fun
                                                                       (q83 : ¬Tropic.Good q6 false false q15) => have q84 := (Tropic.Lin.ofGood _ _ false q2 false _ _ (Tropic.spot_intro q6 q22 13 q17 35 rfl rfl) (Tropic.Op.maxComp q6
                                                                       (b - a) q16 q83) :); have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 13)) q84 (Tropic.Pack.spot (Nat.pow 35 20)) q88 :);
                                                                       (Tropic.Lin.finish q6 q22 false q2 false (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.spot_intro q6 q22 19 q2 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 35 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 20)) (Tropic.Pack.spot (Nat.pow 35 12)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19)))))) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot
                                                                       (Nat.pow 35 20)))) (Tropic.Lin.plus _ _ _ _ _ q91 _ q89) 0 (@Tropic.checked q6 q22 _ 35 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q55) :) :); have q95 := (fun
                                                                       (q82 : Tropic.Cmp q6 q37 q2 q15) => Tropic.Step.cmp_link _ _ _ _ q82 (Tropic.Step.cmp_z _ _ _ _ q55) (Classical.byContradiction q93) :);
                                                                       have q96 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q22 11 q15 35 rfl rfl) q95 :); have q97 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                       (Nat.pow 35 11)) q96 (Tropic.Pack.spot (Nat.pow 35 20)) q88 :); have q98 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) q81 _ q97 :);
                                                                       (Tropic.Lin.finish q6 q22 false q2 false (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.spot_intro q6 q22 19 q2 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 5)))
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7))
                                                                          (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0))
                                                                          (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                          (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))))) (Tropic.Pack.swap
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 20)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))))))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))
                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 20))))) (Tropic.Lin.plus _ _ _ _ _ q74 _ q98) 0
                                                                          (@Tropic.checked q6 q22 _ 35 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q55) :)
                                                                     have q101 := Tropic.Op.impApp _ _ (@res_approx G q2) (Classical.byContradiction q100)
                                                                     have q102 := @Iff.mp _ (¬Tropic.Cmp q6 (v G) q9 q20) (@Iff.refl _) q101
                                                                     let q109 := R.val q3
                                                                     have q130 := Tropic.Op.subRow q6 (R.val (res G b)) (R.val (res G a))
                                                                     have q131 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q22 4 q7 35 rfl rfl) _ _ q25 _ _ q23 q130
                                                                     have q132 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.radd q6 q22 q18 _ (Tropic.spot_intro q6 q22 15 q18 35 rfl rfl) q7 _
                                                                       (Tropic.spot_intro q6 q22 4 q7 35 rfl rfl) q11 _ (Tropic.spot_intro q6 q22 3 q11 35 rfl rfl) (@Tropic.Op.subRow q6 q11 q7))) _ q24
                                                                     have q133 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q22 _ (@Tropic.Lin.rzNeg q6 q22 _ q26) _ (@Tropic.Lin.rzNeg q6 q22 _ q29)) _ (@Tropic.Lin.rzPlus q6 q22 _
                                                                       (@Tropic.Lin.radd q6 q22 q15 _ (Tropic.spot_intro q6 q22 11 q15 35 rfl rfl) _ _ (Tropic.spot_intro q6 q22 10 (b - a) 35 rfl rfl) q14 _
                                                                       (Tropic.spot_intro q6 q22 12 q14 35 rfl rfl) (@Tropic.Op.subRow q6 q14 _)) _ (@Tropic.Lin.rzNeg q6 q22 _ q30))
                                                                     have q134 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q131 _ q132) _ q133
                                                                     have q135 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q16)
                                                                     have q136 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q6 q22 14 q16 35 rfl rfl) q135
                                                                     have q139 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q22 _ (@Tropic.Lin.rzNeg q6 q22 _ q131) _ (@Tropic.Lin.radd q6 q22 q18 _
                                                                       (Tropic.spot_intro q6 q22 15 q18 35 rfl rfl) q7 _ (Tropic.spot_intro q6 q22 4 q7 35 rfl rfl) q11 _ (Tropic.spot_intro q6 q22 3 q11 35 rfl rfl)
                                                                       (@Tropic.Op.subRow q6 q11 q7))) _ (@Tropic.Lin.rzPlus q6 q22 _ (@Tropic.Lin.radd q6 q22 q12 _ (Tropic.spot_intro q6 q22 2 q12 35 rfl rfl) q11 _
                                                                       (Tropic.spot_intro q6 q22 3 q11 35 rfl rfl) q10 _ (Tropic.spot_intro q6 q22 17 q10 35 rfl rfl) (@Tropic.Op.subRow q6 q10 q11)) _ q49)
                                                                     have q140 := Tropic.Lin.rzPlus _ _ _ q139 _ (@Tropic.Lin.rzPlus q6 q22 _ q27 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q56))
                                                                     have q177 := Tropic.Lin.ofGood _ _ true q17 false _ _ (Tropic.spot_intro q6 q22 15 q18 35 rfl rfl) (Tropic.Op.maxX q6 q7 q16)
                                                                     have q217 := Tropic.Lin.ofGood _ _ true q18 false _ _ (Tropic.spot_intro q6 q22 13 q17 35 rfl rfl) (Tropic.Op.maxY q6 (b - a) q16)
                                                                     have q219 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q6 q22 14 q16 35 rfl rfl) q135
                                                                     have q266 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q22 16 q19 35 rfl rfl) _ _ (Tropic.spot_intro q6 q22 14 q16 35 rfl rfl) _ _
                                                                       (Tropic.spot_intro q6 q22 3 q11 35 rfl rfl) (Tropic.Op.subRow q6 q11 q16)
                                                                     have q267 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.radd q6 q22 q18 _ (Tropic.spot_intro q6 q22 15 q18 35 rfl rfl) q7 _
                                                                       (Tropic.spot_intro q6 q22 4 q7 35 rfl rfl) q11 _ (Tropic.spot_intro q6 q22 3 q11 35 rfl rfl) (@Tropic.Op.subRow q6 q11 q7))) _ q266
                                                                     have q268 := Tropic.Lin.ofGood _ _ false q7 true _ _ (Tropic.spot_intro q6 q22 14 q16 35 rfl rfl) rfl
                                                                     have q269 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q267) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))) q268
                                                                     have q283 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzPlus q6 q22 _ (@Tropic.Lin.radd q6 q22 q18 _ (Tropic.spot_intro q6 q22 15 q18 35 rfl rfl) q7 _
                                                                       (Tropic.spot_intro q6 q22 4 q7 35 rfl rfl) q11 _ (Tropic.spot_intro q6 q22 3 q11 35 rfl rfl) (@Tropic.Op.subRow q6 q11 q7)) _ (@Tropic.Lin.rzNeg q6 q22 _ q266))
                                                                     have q284 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q6 q22 14 q16 35 rfl rfl) q135
                                                                     have q285 := Tropic.Lin.plus _ _ _ _ _ q283 (Tropic.Pack.spot (Nat.pow 35 14)) q284
                                                                     have q306 := Tropic.Lin.ofGood _ _ true q7 false _ _ (Tropic.spot_intro q6 q22 11 q15 35 rfl rfl) (Tropic.Op.maxX q6 (b - a) q16)
                                                                     have q324 := @Iff.mp _ (¬Tropic.Cmp q6 (v G) q9 q8) (@Iff.refl _) (Tropic.Op.impApp _ _ (@res_approx G a) ma)
                                                                     have q326 := Tropic.checked q6 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 35 3))))))) 35 rfl rfl
                                                                     have q328 := fun (q1 : ¬res G q2 = q3) => have q105 := (fun (q103 : Tropic.Good q6 false false q12) => q1 (@Iff.mpr _ _ (@RTrop.eq G _ q3) (@Iff.mpr _ _
                                                                       (@Tropic.Op.eqSub q6 q10 q11) q103)) :); have q110 := (fun (q108 : q10 = q109) => q1 (@Iff.mpr _ _ (@RTrop.eq G _ q3) q108) :); have q111 := (Tropic.Op.impApp _ _
                                                                       (@R.gap G (res G q2) q3) (Iff.mpr (@Iff.refl _) q110) :); have q113 := (fun (q107 : ¬Tropic.Cmp q6 (v G) q9 q12) => @Iff.mp _ (¬¬Grow (v G) 1 (q10 - q109))
                                                                       (@Iff.refl _) q111 (@Iff.mpr _ _ (@Iff.refl _) q107) :); have q114 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q22 1 q9 35 rfl rfl) _ _
                                                                       (Tropic.spot_intro q6 q22 2 q12 35 rfl rfl) (Classical.byContradiction q113) (Tropic.Step.cmp_z _ _ _ _ q59) (Tropic.Mag.rootMark q6 (v G)) :); have q144 := (fun
                                                                       (q142 : Tropic.Cmp q6 q37 q12 q20) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q6 q22 _ _ q20 _ (Tropic.spot_intro q6 q22 18 q20 35 rfl rfl) q9 _
                                                                       (Tropic.spot_intro q6 q22 1 q9 35 rfl rfl) q102 (@Tropic.Step.cmp_link q6 q37 q12 q20 q142 q105) _ (@Tropic.Mag.plus q6 q22 _ _ q114 _
                                                                       (@Tropic.Mag.weak q6 q22 _ q37 q12 _ (Tropic.spot_intro q6 q22 2 q12 35 rfl rfl) q20 _ (Tropic.spot_intro q6 q22 18 q20 35 rfl rfl) q142 q105 (Tropic.Mag.twoMark q6
                                                                       (v G)))) (@Tropic.checked q6 q22 _ 35 rfl rfl)) :); have q145 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q22 18 q20 35 rfl rfl) q144 :);
                                                                       have q150 := (fun (q148 : Tropic.Cmp q6 q37 q12 q13) => have q149 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 7 q13 35 rfl rfl) _ _
                                                                       (Tropic.spot_intro q6 q22 1 q9 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@res_approx G b) mb)) (Tropic.Step.cmp_link _ _ _ _ q148 q105) _
                                                                       (@Tropic.Mag.plus q6 q22 _ _ q114 _ (@Tropic.Mag.weak q6 q22 _ q37 q12 _ (Tropic.spot_intro q6 q22 2 q12 35 rfl rfl) q13 _
                                                                       (Tropic.spot_intro q6 q22 7 q13 35 rfl rfl) q148 q105 (Tropic.Mag.twoMark q6 (v G)))) (@Tropic.checked q6 q22 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q149 :) :);
                                                                       have q151 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q22 7 q13 35 rfl rfl) q150 :); have q154 := (fun (q152 : Tropic.Cmp q6 q37 q12 q8) =>
                                                                       have q153 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q8 35 rfl rfl) _ _ (Tropic.spot_intro q6 q22 1 q9 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                       (@Tropic.Op.impApp _ _ (@res_approx G a) ma)) (Tropic.Step.cmp_link _ _ _ _ q152 q105) _ (@Tropic.Mag.plus q6 q22 _ _ q114 _ (@Tropic.Mag.weak q6 q22 _ q37 q12 _
                                                                       (Tropic.spot_intro q6 q22 2 q12 35 rfl rfl) q8 _ (Tropic.spot_intro q6 q22 0 q8 35 rfl rfl) q152 q105 (Tropic.Mag.twoMark q6 (v G))))
                                                                       (@Tropic.checked q6 q22 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q153 :) :); have q155 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                       (Tropic.spot_intro q6 q22 0 q8 35 rfl rfl) q154 :); have q156 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 7)) q151 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 35 0))) q155 :); have q163 := (fun (q161 : Tropic.Cmp q6 q37 q12 q21) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q6 q22 _ _ q21 _
                                                                       (Tropic.spot_intro q6 q22 20 q21 35 rfl rfl) q9 _ (Tropic.spot_intro q6 q22 1 q9 35 rfl rfl) q59 (@Tropic.Step.cmp_link q6 q37 q12 q21 q161 q105) _
                                                                       (@Tropic.Mag.plus q6 q22 _ _ q114 _ (@Tropic.Mag.weak q6 q22 _ q37 q12 _ (Tropic.spot_intro q6 q22 2 q12 35 rfl rfl) q21 _
                                                                       (Tropic.spot_intro q6 q22 20 q21 35 rfl rfl) q161 q105 (Tropic.Mag.twoMark q6 (v G)))) (@Tropic.checked q6 q22 _ 35 rfl rfl)) :);
                                                                       have q164 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q22 20 q21 35 rfl rfl) q163 :); have q245 := (fun (q47 : Tropic.Cmp q6 q37 q12 q10) =>
                                                                       have q117 := (fun (q54 : Tropic.Cmp q6 q37 q10 q20) => have q106 := (Tropic.Step.cmp_link _ _ _ _ q54 (Tropic.Step.cmp_link _ _ _ _ q47 q105) :);
                                                                       have q115 := (Tropic.Mag.plus _ _ _ _ q114 _ (@Tropic.Mag.plus q6 q22 _ _ (@Tropic.Mag.weak q6 q22 _ q37 q12 _ (Tropic.spot_intro q6 q22 2 q12 35 rfl rfl) q10 _
                                                                       (Tropic.spot_intro q6 q22 17 q10 35 rfl rfl) q47 q105 (Tropic.Mag.twoMark q6 (v G))) _ (@Tropic.Mag.weak q6 q22 _ q37 q10 _
                                                                       (Tropic.spot_intro q6 q22 17 q10 35 rfl rfl) q20 _ (Tropic.spot_intro q6 q22 18 q20 35 rfl rfl) q54 (Tropic.Step.cmp_link _ _ _ _ q47 q105) (Tropic.Mag.twoMark q6
                                                                       (v G)))) :); have q116 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 18 q20 35 rfl rfl) _ _ (Tropic.spot_intro q6 q22 1 q9 35 rfl rfl) q102 q106 _ q115
                                                                       (@Tropic.checked q6 q22 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q116 :) :); have q118 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                       (Tropic.spot_intro q6 q22 18 q20 35 rfl rfl) q117 :); have q123 := (fun (q120 : Tropic.Cmp q6 q37 q10 q21) => have q121 := (Tropic.Step.cmp_link _ _ _ _ q120
                                                                       (Tropic.Step.cmp_link _ _ _ _ q47 q105) :); have q122 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 20 q21 35 rfl rfl) _ _
                                                                       (Tropic.spot_intro q6 q22 1 q9 35 rfl rfl) q59 q121 _ (@Tropic.Mag.plus q6 q22 _ _ q114 _ (@Tropic.Mag.plus q6 q22 _ _ (@Tropic.Mag.weak q6 q22 _ q37 q12 _
                                                                       (Tropic.spot_intro q6 q22 2 q12 35 rfl rfl) q10 _ (Tropic.spot_intro q6 q22 17 q10 35 rfl rfl) q47 q105 (Tropic.Mag.twoMark q6 (v G))) _
                                                                       (@Tropic.Mag.weak q6 q22 _ q37 q10 _ (Tropic.spot_intro q6 q22 17 q10 35 rfl rfl) q21 _ (Tropic.spot_intro q6 q22 20 q21 35 rfl rfl) q120
                                                                       (Tropic.Step.cmp_link _ _ _ _ q47 q105) (Tropic.Mag.twoMark q6 (v G))))) (@Tropic.checked q6 q22 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q122 :) :);
                                                                       have q124 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q22 20 q21 35 rfl rfl) q123 :); have q128 := (fun (q48 : ¬Tropic.Cmp q6 q37 q10 q17) =>
                                                                       have q119 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q22 13 q17 35 rfl rfl) q48 :); have q125 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                       (Nat.pow 35 13)) q119 (Tropic.Pack.spot (Nat.pow 35 20)) q124 :); have q126 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 35 18))) q118 _ q125 :); (Tropic.Lin.finish q6 q22 false q10 false (Tropic.Pack.spot (Nat.pow 35 17)) (Tropic.spot_intro q6 q22 17 q10 35 rfl rfl)
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 18)) (Tropic.Pack.spot (Nat.pow 35 17)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13))
                                                                       (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 35 20)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))))))) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.plus
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 20)))))
                                                                       (Tropic.Lin.plus _ _ _ _ _ q53 _ q126) 0 (@Tropic.checked q6 q22 _ 35 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q47 q105) :) :); have q159 := (fun
                                                                       (q157 : ¬Tropic.Good q6 false false q15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q128) (Tropic.Step.cmp_link _ _ _ _ q47 q105) (Tropic.Op.maxComp q6
                                                                       (b - a) q16 q157) :); have q160 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q6 q22 11 q15 35 rfl rfl) (Classical.byContradiction q159) :);
                                                                       have q165 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 11)) q160 (Tropic.Pack.spot (Nat.pow 35 20)) q164 :); have q168 := (fun
                                                                       (q138 : Tropic.Good q6 false false q18) => have q141 := (Tropic.Lin.ofGood _ _ false q12 true _ _ (Tropic.spot_intro q6 q22 15 q18 35 rfl rfl) q138 :);
                                                                       have q146 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))) q141 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))) q145 :);
                                                                       have q147 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q12 _ q140) _ q146 :); have q166 := (Tropic.Lin.plus _ _ _ _ _ q147 _
                                                                       (Tropic.Lin.plus _ _ _ _ _ q156 _ q165) :); (Tropic.Lin.finish q6 q22 false q12 false (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q6 q22 2 q12 35 rfl rfl)
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 35 18)) (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 35 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 35 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 35 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot
                                                                       (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 20))
                                                                       (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 20))))) q166 0 (@Tropic.checked q6 q22 _ 35 rfl rfl) q105 :) :);
                                                                       have q169 := (Tropic.Lin.ofGood _ _ false q11 false _ _ (Tropic.spot_intro q6 q22 16 q19 35 rfl rfl) (Tropic.Op.maxComp q6 q7 q16 q168) :);
                                                                       have q170 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 14)) q43 (Tropic.Pack.spot (Nat.pow 35 16)) q169 :); have q172 := (fun
                                                                       (q137 : ¬Tropic.Good q6 false false q11) => Tropic.Lin.finish q6 q22 false q11 false (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.spot_intro q6 q22 3 q11 35 rfl rfl)
                                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 16)))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q170) 0
                                                                       (@Tropic.checked q6 q22 _ 35 rfl rfl) q137 :); have q173 := (Tropic.Step.of_zero q6 q11 true (Classical.byContradiction q172) :);
                                                                       have q174 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q6 q22 3 q11 35 rfl rfl) q173 :); have q175 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                       (Nat.pow 35 14)) q136 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) q174 :); have q176 := (Tropic.Lin.plus _ _ _ _ _
                                                                       (Tropic.Lin.ofZero _ _ true q17 _ q134) _ q175 :); have q179 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q128)
                                                                       (Tropic.Step.cmp_link _ _ _ _ q47 q105) :); have q188 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q159) :);
                                                                       have q189 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q6 q22 11 q15 35 rfl rfl) q188 :); have q195 := (fun (q192 : Tropic.Good q6 true true q17) =>
                                                                       have q193 := (Tropic.Step.sign_zero _ q17 (Tropic.Op.maxY q6 (b - a) q16) q192 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q128)
                                                                       (Tropic.Step.cmp_link _ _ _ _ q47 q105) q193 :) :); have q200 := (fun (q180 : ¬Tropic.Good q6 false false q13) => have q184 := (fun (q182 : Tropic.Cmp q6 q37 q17 q13) =>
                                                                       have q183 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 7 q13 35 rfl rfl) _ _ (Tropic.spot_intro q6 q22 1 q9 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                       (@Tropic.Op.impApp _ _ (@res_approx G b) mb)) q180 _ (@Tropic.Mag.plus q6 q22 _ _ (@Tropic.Mag.plus q6 q22 _ _ q114 _ (@Tropic.Mag.weak q6 q22 _ q37 q12 _
                                                                       (Tropic.spot_intro q6 q22 2 q12 35 rfl rfl) q10 _ (Tropic.spot_intro q6 q22 17 q10 35 rfl rfl) q47 q105 (Tropic.Mag.twoMark q6 (v G)))) _ (@Tropic.Mag.plus q6 q22 _ _
                                                                       (@Tropic.Mag.weak q6 q22 _ q37 q10 _ (Tropic.spot_intro q6 q22 17 q10 35 rfl rfl) q17 _ (Tropic.spot_intro q6 q22 13 q17 35 rfl rfl) (Classical.byContradiction q128)
                                                                       (Tropic.Step.cmp_link _ _ _ _ q47 q105) (Tropic.Mag.twoMark q6 (v G))) _ (@Tropic.Mag.weak q6 q22 _ q37 q17 _ (Tropic.spot_intro q6 q22 13 q17 35 rfl rfl) q13 _
                                                                       (Tropic.spot_intro q6 q22 7 q13 35 rfl rfl) q182 q179 (Tropic.Mag.twoMark q6 (v G))))) (@Tropic.checked q6 q22 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q183 :) :);
                                                                       have q185 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q22 7 q13 35 rfl rfl) q184 :); have q186 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                       (Nat.pow 35 15)) q177 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) q185 :); have q197 := (fun (q181 : ¬Tropic.Promo q6 false q17 q8) =>
                                                                       have q187 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q8 35 rfl rfl) q181 :); have q190 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                       (Nat.pow 35 0)) q187 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) q189 :); have q191 := (Tropic.Lin.plus _ _ _ _ _ q176 _
                                                                       (Tropic.Lin.plus _ _ _ _ _ q186 _ q190) :); (Tropic.Lin.finish q6 q22 true q17 true (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.spot_intro q6 q22 13 q17 35 rfl rfl)
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot
                                                                       (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))))
                                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 35 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 35 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 14)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 35 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11)))))) q191 0 (@Tropic.checked q6 q22 _ 35 rfl rfl) q195 :) :);
                                                                       have q198 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q197) :); have q199 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                       (Tropic.spot_intro q6 q22 0 q8 35 rfl rfl) _ _ (Tropic.spot_intro q6 q22 1 q9 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@res_approx G a) ma))
                                                                       (Tropic.Step.cmp_link _ q37 _ _ q198 q179) _ (@Tropic.Mag.plus q6 q22 _ _ (@Tropic.Mag.plus q6 q22 _ _ q114 _ (@Tropic.Mag.weak q6 q22 _ q37 q12 _
                                                                       (Tropic.spot_intro q6 q22 2 q12 35 rfl rfl) q10 _ (Tropic.spot_intro q6 q22 17 q10 35 rfl rfl) q47 q105 (Tropic.Mag.twoMark q6 (v G)))) _ (@Tropic.Mag.plus q6 q22 _ _
                                                                       (@Tropic.Mag.weak q6 q22 _ q37 q10 _ (Tropic.spot_intro q6 q22 17 q10 35 rfl rfl) q17 _ (Tropic.spot_intro q6 q22 13 q17 35 rfl rfl) (Classical.byContradiction q128)
                                                                       (Tropic.Step.cmp_link _ _ _ _ q47 q105) (Tropic.Mag.twoMark q6 (v G))) _ (@Tropic.Mag.weak q6 q22 _ q37 q17 _ (Tropic.spot_intro q6 q22 13 q17 35 rfl rfl) q8 _
                                                                       (Tropic.spot_intro q6 q22 0 q8 35 rfl rfl) q198 q179 (Tropic.Mag.twoMark q6 (v G))))) (@Tropic.checked q6 q22 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q199 :) :);
                                                                       have q202 := (fun (q178 : Tropic.Cmp q6 q37 q17 q13) => Tropic.Step.cmp_link _ _ _ _ q178 q179 (Classical.byContradiction q200) :);
                                                                       have q203 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q22 7 q13 35 rfl rfl) q202 :); have q204 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                       (Nat.pow 35 15)) q177 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) q203 :); have q208 := (Tropic.Step.of_zero q6 q13 true (Classical.byContradiction q200) :);
                                                                       have q209 := (fun (q207 : Tropic.Promo q6 true q18 q13) => Tropic.Step.promo_sign _ _ _ _ q207 q208 :); have q210 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                       (Tropic.spot_intro q6 q22 7 q13 35 rfl rfl) q209 :); have q215 := (fun (q213 : Tropic.Cmp q6 q37 q18 q15) => Tropic.Step.cmp_link _ _ _ _ q213 q168
                                                                       (Classical.byContradiction q159) :); have q216 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q22 11 q15 35 rfl rfl) q215 :);
                                                                       have q218 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) q216 (Tropic.Pack.spot (Nat.pow 35 13)) q217 :);
                                                                       have q220 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q6 q22 3 q11 35 rfl rfl) q173 :); have q221 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                       (Nat.pow 35 14)) q219 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) q220 :); have q222 := (Tropic.Lin.plus _ _ _ _ _
                                                                       (@Tropic.Lin.ofZero q6 q22 _ q18 _ q134) _ q221 :); have q231 := (fun (q224 : Tropic.Good q6 true true q18) => have q225 := (Tropic.Step.sign_zero _ q18
                                                                       (Tropic.Op.maxX q6 q7 q16) q224 :); have q226 := (Tropic.Lin.ofGood _ _ false q12 true _ _ (Tropic.spot_intro q6 q22 15 q18 35 rfl rfl) q225 :);
                                                                       have q227 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))) q226 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))) q145 :);
                                                                       have q228 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q12 _ q140) _ q227 :); have q229 := (Tropic.Lin.plus _ _ _ _ _ q228 _
                                                                       (Tropic.Lin.plus _ _ _ _ _ q156 _ q165) :); (Tropic.Lin.finish q6 q22 false q12 false (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q6 q22 2 q12 35 rfl rfl)
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 35 18)) (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 35 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 35 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 35 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot
                                                                       (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 20))
                                                                       (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 20))))) q229 0 (@Tropic.checked q6 q22 _ 35 rfl rfl) q105 :) :);
                                                                       have q233 := (fun (q206 : ¬Tropic.Promo q6 false q18 q8) => have q211 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q8 35 rfl rfl) q206 :);
                                                                       have q212 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) q210 (Tropic.Pack.spot (Nat.pow 35 0)) q211 :);
                                                                       have q223 := (Tropic.Lin.plus _ _ _ _ _ q222 _ (Tropic.Lin.plus _ _ _ _ _ q212 _ q218) :); (Tropic.Lin.finish q6 q22 true q18 true (Tropic.Pack.spot (Nat.pow 35 15))
                                                                       (Tropic.spot_intro q6 q22 15 q18 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 5)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot
                                                                       (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11))
                                                                       (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.spot
                                                                       (Nat.pow 35 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.spot (Nat.pow 35 13))))) q223 0
                                                                       (@Tropic.checked q6 q22 _ 35 rfl rfl) q231 :) :); have q234 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q233) :); have q237 := (fun
                                                                       (q205 : Tropic.Promo q6 false q17 q8) => have q235 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q22 _ _ q114 _ (@Tropic.Mag.weak q6 q22 _ q37 q12 _
                                                                       (Tropic.spot_intro q6 q22 2 q12 35 rfl rfl) q10 _ (Tropic.spot_intro q6 q22 17 q10 35 rfl rfl) q47 q105 (Tropic.Mag.twoMark q6 (v G)))) _ (@Tropic.Mag.plus q6 q22 _ _
                                                                       (@Tropic.Mag.weak q6 q22 _ q37 q10 _ (Tropic.spot_intro q6 q22 17 q10 35 rfl rfl) q17 _ (Tropic.spot_intro q6 q22 13 q17 35 rfl rfl) (Classical.byContradiction q128)
                                                                       (Tropic.Step.cmp_link _ _ _ _ q47 q105) (Tropic.Mag.twoMark q6 (v G))) _ (@Tropic.Mag.weak q6 q22 _ q37 q17 _ (Tropic.spot_intro q6 q22 13 q17 35 rfl rfl) q8 _
                                                                       (Tropic.spot_intro q6 q22 0 q8 35 rfl rfl) (@Tropic.Step.promo_cmp q6 q17 q8 _ q205) q179 (Tropic.Mag.twoMark q6 (v G)))) :);
                                                                       have q236 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q8 35 rfl rfl) _ _ (Tropic.spot_intro q6 q22 1 q9 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                       (@Tropic.Op.impApp _ _ (@res_approx G a) ma)) (Tropic.Step.cmp_link _ q37 _ _ q234 q168) _ q235 (@Tropic.checked q6 q22 _ 35 rfl rfl) :);
                                                                       (Tropic.Mag.finish _ _ q236 :) :); have q238 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q8 35 rfl rfl) q237 :);
                                                                       have q239 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 0)) q238 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) q189 :);
                                                                       have q240 := (Tropic.Lin.plus _ _ _ _ _ q176 _ (Tropic.Lin.plus _ _ _ _ _ q204 _ q239) :); have q242 := (fun (q129 : ¬Tropic.Good q6 true true q17) =>
                                                                       Tropic.Lin.finish q6 q22 true q17 true (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.spot_intro q6 q22 13 q17 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot
                                                                       (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot
                                                                       (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))))) (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))))
                                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 35 12)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 35 11)))))) q240 0 (@Tropic.checked q6 q22 _ 35 rfl rfl) q129 :); have q243 := (Tropic.Step.sign_zero _ q17 (Tropic.Op.maxY q6 (b - a) q16)
                                                                       (Classical.byContradiction q242) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q128) (Tropic.Step.cmp_link _ _ _ _ q47 q105) q243 :) :);
                                                                       have q246 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q22 17 q10 35 rfl rfl) q245 :); have q251 := (fun (q46 : ¬Tropic.Cmp q6 q37 q12 q11) =>
                                                                       have q247 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q22 3 q11 35 rfl rfl) q46 :); have q248 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                       (Nat.pow 35 17)) q246 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) q247 :); have q249 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q22 _ q12 _
                                                                       (@Tropic.Lin.radd q6 q22 q12 _ (Tropic.spot_intro q6 q22 2 q12 35 rfl rfl) q11 _ (Tropic.spot_intro q6 q22 3 q11 35 rfl rfl) q10 _
                                                                       (@Tropic.spot_intro q6 q22 17 q10 35 rfl rfl) (@Tropic.Op.subRow q6 q10 q11))) _ q248 :); (Tropic.Lin.finish q6 q22 false q12 false (Tropic.Pack.spot (Nat.pow 35 2))
                                                                       (Tropic.spot_intro q6 q22 2 q12 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 3)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) q249 0
                                                                       (@Tropic.checked q6 q22 _ 35 rfl rfl) q105 :) :); have q252 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q251) q105 :); have q254 := (fun
                                                                       (q41 : ¬Tropic.Good q6 false false q18) => have q44 := (Tropic.Lin.ofGood _ _ false q11 false _ _ (Tropic.spot_intro q6 q22 16 q19 35 rfl rfl)
                                                                       (Tropic.Op.maxComp q6 q7 q16 q41) :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 14)) q43 (Tropic.Pack.spot (Nat.pow 35 16)) q44 :);
                                                                       (Tropic.Lin.finish q6 q22 false q11 false (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.spot_intro q6 q22 3 q11 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 16)))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q45) 0
                                                                       (@Tropic.checked q6 q22 _ 35 rfl rfl) q252 :) :); have q255 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q6 q22 15 q18 35 rfl rfl)
                                                                       (Classical.byContradiction q254) :); have q258 := (fun (q38 : ¬Tropic.Cmp q6 q37 q11 q7) => have q40 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                       (Tropic.spot_intro q6 q22 4 q7 35 rfl rfl) q38 :); have q256 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 4)) q40 (Tropic.Pack.spot
                                                                       (Nat.pow 35 15)) q255 :); (Tropic.Lin.finish q6 q22 false q11 false (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.spot_intro q6 q22 3 q11 35 rfl rfl) (Tropic.Pack.plus
                                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 35 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 15)))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q256) 0
                                                                       (@Tropic.checked q6 q22 _ 35 rfl rfl) q252 :) :); have q259 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q258) q252 :); have q263 := (fun
                                                                       (q261 : Tropic.Good q6 false false q19) => Tropic.Lin.finish q6 q22 false q11 false (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.spot_intro q6 q22 3 q11 35 rfl rfl)
                                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 16)))) (@Tropic.Lin.plus q6 q22 _ q11 _ q42 _
                                                                       (@Tropic.Lin.plus q6 q22 _ q11 _ q43 _ (@Tropic.Lin.ofGood q6 q22 _ q11 _ q19 _ (Tropic.spot_intro q6 q22 16 q19 35 rfl rfl) q261))) 0
                                                                       (@Tropic.checked q6 q22 _ 35 rfl rfl) q252 :); have q270 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q22 15 q18 35 rfl rfl)
                                                                       (Classical.byContradiction q254) :); have q274 := (fun (q265 : ¬Tropic.Cmp q6 q37 q7 q19) => have q271 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                       (Tropic.spot_intro q6 q22 16 q19 35 rfl rfl) q265 :); have q272 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 15)) q270 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 35 16))) q271 :); (Tropic.Lin.finish q6 q22 false q7 true (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.spot_intro q6 q22 4 q7 35 rfl rfl) (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 4)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 14)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))))) (Tropic.Lin.plus _ _ _ _ _ q269 _ q272) 0 (@Tropic.checked q6 q22 _ 35 rfl rfl) q259 :) :);
                                                                       have q275 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q22 4 q7 35 rfl rfl) _ _ (Tropic.spot_intro q6 q22 16 q19 35 rfl rfl)
                                                                       (Classical.byContradiction q274) q259 (Tropic.Mag.twoMark q6 (v G)) :); have q276 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q22 3 q11 35 rfl rfl) _ _
                                                                       (Tropic.spot_intro q6 q22 4 q7 35 rfl rfl) (Classical.byContradiction q258) q252 (Tropic.Mag.twoMark q6 (v G)) :); have q287 := (Tropic.Step.of_zero _ _ true
                                                                       (Classical.byContradiction q254) :); have q288 := (Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q6 q22 15 q18 35 rfl rfl) q287 :); have q295 := (fun
                                                                       (q290 : Tropic.Good q6 true true q19) => have q291 := (Tropic.Step.sign_zero _ q19 (Tropic.Op.maxY q6 q7 q16) q290 :);
                                                                       have q292 := (Tropic.Lin.ofGood _ _ false q11 false _ _ (Tropic.spot_intro q6 q22 16 q19 35 rfl rfl) q291 :); have q293 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                       (Nat.pow 35 14)) q43 (Tropic.Pack.spot (Nat.pow 35 16)) q292 :); (Tropic.Lin.finish q6 q22 false q11 false (Tropic.Pack.spot (Nat.pow 35 3))
                                                                       (Tropic.spot_intro q6 q22 3 q11 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot
                                                                       (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 16))))
                                                                       (Tropic.Lin.plus _ _ _ _ _ q42 _ q293) 0 (@Tropic.checked q6 q22 _ 35 rfl rfl) q252 :) :); have q297 := (fun (q282 : ¬Tropic.Promo q6 true q19 q7) =>
                                                                       have q286 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q22 4 q7 35 rfl rfl) q282 :); have q289 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 35 4))) q286 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))) q288 :); (Tropic.Lin.finish q6 q22 true q19 true (Tropic.Pack.spot
                                                                       (Nat.pow 35 16)) (Tropic.spot_intro q6 q22 16 q19 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))))) (Tropic.Pack.spot (Nat.pow 35 14)))
                                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))))) (Tropic.Lin.plus _ _ _ _ _ q285 _ q289) 0
                                                                       (@Tropic.checked q6 q22 _ 35 rfl rfl) q295 :) :); have q298 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q297) :);
                                                                       have q299 := (Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q6 q22 16 q19 35 rfl rfl) _ _ (Tropic.spot_intro q6 q22 4 q7 35 rfl rfl) q298 q263
                                                                       (Tropic.Mag.rootMark q6 q37) :); have q301 := (fun (q35 : Tropic.Promo q6 false q7 q13) => have q260 := (Tropic.Step.cmp_link _ q37 _ _
                                                                       (Tropic.Step.promo_cmp _ _ _ _ q35) q259 :); have q280 := (fun (q36 : Tropic.Cmp q6 q37 q19 q13) => have q264 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                       (Tropic.spot_intro q6 q22 16 q19 35 rfl rfl) _ _ (Tropic.spot_intro q6 q22 7 q13 35 rfl rfl) q36 q263 (Tropic.Mag.twoMark q6 (v G)) :);
                                                                       have q277 := (Tropic.Mag.plus _ _ _ _ q264 _ (Tropic.Mag.plus _ _ _ _ q275 _ q276) :); have q278 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q22 _ _ q114 _
                                                                       (@Tropic.Mag.weak q6 q22 _ q37 q12 _ (Tropic.spot_intro q6 q22 2 q12 35 rfl rfl) q11 _ (Tropic.spot_intro q6 q22 3 q11 35 rfl rfl) (Classical.byContradiction q251) q105
                                                                       (Tropic.Mag.twoMark q6 (v G)))) _ q277 :); have q279 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 7 q13 35 rfl rfl) _ _
                                                                       (Tropic.spot_intro q6 q22 1 q9 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@res_approx G b) mb)) q260 _ q278 (@Tropic.checked q6 q22 _ 35 rfl rfl) :);
                                                                       (Tropic.Mag.finish _ _ q279 :) :); have q281 := (Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q6 q22 4 q7 35 rfl rfl) _ _ (Tropic.spot_intro q6 q22 7 q13 35 rfl rfl)
                                                                       (Tropic.Step.promo_cmp _ _ _ _ q35) q259 (Tropic.Mag.rootMark q6 q37) :); have q300 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 7 q13 35 rfl rfl) _ _
                                                                       (Tropic.spot_intro q6 q22 16 q19 35 rfl rfl) q280 q260 _ (Tropic.Mag.plus _ _ _ _ q281 _ q299) (@Tropic.checked q6 q22 _ 35 rfl rfl) :);
                                                                       (Tropic.Mag.finish _ _ q300 :) :); have q302 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q22 7 q13 35 rfl rfl) q301 :);
                                                                       have q303 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))) q34 (Tropic.Pack.spot (Nat.pow 35 7)) q302 :);
                                                                       have q304 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q32) _ q303 :); have q308 := (Tropic.Lin.ofGood _ _ false q12 true _ _
                                                                       (Tropic.spot_intro q6 q22 15 q18 35 rfl rfl) (Classical.byContradiction q254) :); have q309 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 35 15))) q308 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))) q145 :); have q310 := (Tropic.Lin.plus _ _ _ _ _
                                                                       (Tropic.Lin.ofZero _ _ false q12 _ q140) _ q309 :); have q315 := (fun (q307 : Tropic.Good q6 false false q15) => have q311 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _
                                                                       (Tropic.spot_intro q6 q22 11 q15 35 rfl rfl) q307 :); have q312 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 11)) q311 (Tropic.Pack.spot
                                                                       (Nat.pow 35 20)) q164 :); have q313 := (Tropic.Lin.plus _ _ _ _ _ q310 _ (Tropic.Lin.plus _ _ _ _ _ q156 _ q312) :); (Tropic.Lin.finish q6 q22 false q12 false
                                                                       (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q6 q22 2 q12 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 35 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 35 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 35 17)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 18)) (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 35 19)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7))
                                                                       (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0))
                                                                       (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))))) (Tropic.Pack.swap
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 20)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19)))))))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot
                                                                       (Nat.pow 35 20))))) q313 0 (@Tropic.checked q6 q22 _ 35 rfl rfl) q105 :) :); have q316 := (Tropic.Step.of_zero _ q17 true (Tropic.Op.maxComp q6 (b - a) q16 q315) :);
                                                                       have q317 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q22 13 q17 35 rfl rfl) q316 :); have q318 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                       (Nat.pow 35 11)) q306 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))) q317 :); have q320 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q297) :);
                                                                       have q322 := (fun (q4 : ¬Tropic.Promo q6 true q7 q8) => have q305 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q8 35 rfl rfl) q4 :);
                                                                       have q319 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) q305 _ q318 :); (Tropic.Lin.finish q6 q22 true q7 true (Tropic.Pack.spot
                                                                       (Nat.pow 35 4)) (@Tropic.spot_intro q6 _ 4 q7 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))) (Tropic.Pack.plus
                                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 35 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 35 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 35 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot
                                                                       (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot
                                                                       (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.spot
                                                                       (Nat.pow 35 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 35 13)))))) (Tropic.Lin.plus _ _ _ _ _ q304 _ q319) 0 (@Tropic.checked q6 q22 _ 35 rfl rfl) q320 :) :);
                                                                       have q323 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q322) :); have q325 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q22 _ _ q114 _
                                                                       (@Tropic.Mag.weak q6 q22 _ q37 q12 _ (Tropic.spot_intro q6 q22 2 q12 35 rfl rfl) q11 _ (Tropic.spot_intro q6 q22 3 q11 35 rfl rfl) (Classical.byContradiction q251) q105
                                                                       (Tropic.Mag.twoMark q6 (v G)))) _ (@Tropic.Mag.plus q6 q22 _ _ (@Tropic.Mag.weak q6 q22 _ q37 q7 _ (Tropic.spot_intro q6 q22 4 q7 35 rfl rfl) q8 _
                                                                       (Tropic.spot_intro q6 q22 0 q8 35 rfl rfl) q323 q259 (Tropic.Mag.twoMark q6 (v G))) _ q276) :); have q327 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                       (Tropic.spot_intro q6 q22 0 q8 35 rfl rfl) _ _ (Tropic.spot_intro q6 q22 1 q9 35 rfl rfl) q324 (Tropic.Step.cmp_link _ q37 _ _ q323 q259) _ q325 q326 :);
                                                                       (Tropic.Mag.finish _ _ q327 :)
                                                                     exact Classical.byContradiction q328)

theorem reval_line_restrict (ma mb mc md) (h : c ≤ a) (k : b ≤ d)
    {f : ℝˢ → G.R} (lf : Legal f) :
    reval (G.line a b ma mb) f =
      reval (G.line c d mc md) (fun t => if a < t ∧ t ≤ b then f t else 0) := by
  obtain ⟨g,e⟩ := lf.approxRes_on (G.line a b ma mb + G.line c d mc md)
  have w := reval_approx_on (G.line a b ma mb) (by exact fun I => legal_ieval_const g I) (fun i hi => e i (by rw [supp_add]; exact HFinset.mem_union.mpr (.inl hi)))
  rw [show heval (G.line a b ma mb) g = heval (G.line c d mc md)
    (fun t => if a < t ∧ t ≤ b then g t else 0) by
      unfold line; (suffices q0 : ∀ {x17 : ℝ}, ∀ {x18 : ℝ}, (x17 ≤ x18) → ∀ {x20 : ℝ}, ∀ {x21 : ℝ}, (x20 ≤ x21) → ∀ (capture : ℝ), ∀ (x24 : 0 < capture), ∀ (x25 : ℝ → ℝ), @Eq ℝ (@FMeasure.eval ℝ (@Mesh.measure capture (tickMeasure._proof_1
                      ⟨⟨⟨⟨PUnit.unit, capture⟩, x24⟩, x18⟩, x20⟩) x18 x20) (fun x => x25 x)) (@FMeasure.eval ℝ (@Mesh.measure capture (tickMeasure._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, x24⟩, x17⟩, x21⟩) x17 x21) (fun (t : ℝ) => @ite ℝ
                      (x18 < t ∧ t ≤ x20) (Classical.propDecidable (x18 < t ∧ t ≤ x20)) (x25 t) 0)) from (by
                       set_option backward.isDefEq.respectTransparency false in
                       let q4 := fixed ℝ
                       let q33 := Arr q4 q4
                       have q34 := And.left (mesh_spec G)
                       let q35 := tickMeasure q34 a b
                       let q36 := HFinset.pred (supp q35)
                       let q37 := opackOn q36 (ieval g)
                       let q54 := HMeasure q4
                       have q63 := fun (q38 : ShelfModel.Stage) => have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q38) (@Transfer.tr_std q38 ℝ 0) :); have q61 := (fun
                         (q39 : ShelfModel.Sample → ℝ) (q40 : Rep q38 (mesh G) q39) => have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (mesh G) _ q39 q41 q40 :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                         ρ.1.2 < ρ.2) _ _ q42 :); have q60 := (fun (q44 : Reidx q38) (q45 : ∀ (i : ShelfModel.Sample), 0 < q39 (q44.run i)) => have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (mesh G) _ (fun i => q39 (q44.run i))
                         (@Transfer.Prog.models_empty q44.stage) (Rep.reidx q40 q44) :); have q51 := (@Transfer.Prog.models_assumeProof q44.stage ((_ : PUnit.{1}) × ℝ) (fun ρ => 0 < ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ =>
                         ℝ) q4 Transfer.Prog.empty (mesh G)) q34 (fun i => ⟨PUnit.unit, q39 (q44.run i)⟩) q45 q50 :); have q58 := (fun (q46 : ShelfModel.Sample → ℝ) (q47 : Rep q44.stage a q46) => have q52 := (Transfer.Prog.models_push _
                         (fun ρ => ℝ) q4 _ a _ q46 q51 q47 :); have q56 := (fun (q48 : ShelfModel.Sample → ℝ) (q49 : Rep q44.stage b q48) => have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _ q48 q52 q49 :);
                         have q55 := (Transfer.Prog.fits _ (fun ρ => FMeasure ℝ) (fun ρ => Mesh.measure ρ.1.1.2 ρ.1.2 ρ.2) _ q54 _ q53 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
                         (@Transfer.Prog.models_empty q44.stage) (@Transfer.tr_std q44.stage Type ℝ))) :); (Transfer.doneBase q44.stage _ q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44.stage Type ℝ) q56 :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44.stage Type ℝ) q58 :) :); (Transfer.dischargeProof _ _ _ q34 _ q43 q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 Type ℝ) q61 :)
                       let q83 := tickMeasure q34 c d
                       let q84 := HFinset.pred (supp q83)
                       let q85 := opackOn q84 fun t => if a < t ∧ t ≤ b then ieval g t else 0
                       have q110 := fun (q86 : ShelfModel.Stage) => have q89 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q86) (@Transfer.tr_std q86 ℝ 0) :); have q108 := (fun
                         (q87 : ShelfModel.Sample → ℝ) (q88 : Rep q86 (mesh G) q87) => have q90 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (mesh G) _ q87 q89 q88 :); have q91 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                         ρ.1.2 < ρ.2) _ _ q90 :); have q107 := (fun (q92 : Reidx q86) (q93 : ∀ (i : ShelfModel.Sample), 0 < q87 (q92.run i)) => have q98 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (mesh G) _ (fun i => q87 (q92.run i))
                         (@Transfer.Prog.models_empty q92.stage) (Rep.reidx q88 q92) :); have q99 := (@Transfer.Prog.models_assumeProof q92.stage ((_ : PUnit.{1}) × ℝ) (fun ρ => 0 < ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ =>
                         ℝ) q4 Transfer.Prog.empty (mesh G)) q34 (fun i => ⟨PUnit.unit, q87 (q92.run i)⟩) q93 q98 :); have q105 := (fun (q94 : ShelfModel.Sample → ℝ) (q95 : Rep q92.stage c q94) => have q100 := (Transfer.Prog.models_push _
                         (fun ρ => ℝ) q4 _ c _ q94 q99 q95 :); have q103 := (fun (q96 : ShelfModel.Sample → ℝ) (q97 : Rep q92.stage d q96) => have q101 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ d _ q96 q100 q97 :);
                         have q102 := (Transfer.Prog.fits _ (fun ρ => FMeasure ℝ) (fun ρ => Mesh.measure ρ.1.1.2 ρ.1.2 ρ.2) _ q54 _ q101 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
                         (@Transfer.Prog.models_empty q92.stage) (@Transfer.tr_std q92.stage Type ℝ))) :); (Transfer.doneBase q92.stage _ q102 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92.stage Type ℝ) q103 :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92.stage Type ℝ) q105 :) :); (Transfer.dischargeProof _ _ _ q34 _ q91 q107 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q86 Type ℝ) q108 :)
                       have q160 := fun (q1 : ShelfModel.Stage) => have q158 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 c q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ c _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                         have q156 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 a q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q5 q7 q6 :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                         ρ.1.2 ≤ ρ.2) _ _ q8 :); have q155 := (fun (q10 : Reidx q1) (q11 : ∀ (i : ShelfModel.Sample), q2 (q10.run i) ≤ q5 (q10.run i)) => have q153 := (fun (q12 : ShelfModel.Sample → ℝ) (q13 : Rep q10.stage b q12) =>
                         have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _ q12 (@Transfer.Prog.models_empty q10.stage) q13 :); have q151 := (fun (q14 : ShelfModel.Sample → ℝ) (q15 : Rep q10.stage d q14) =>
                         have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ d _ q14 q16 q15 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q17 :); have q150 := (fun (q19 : Reidx q10.stage)
                         (q20 : ∀ (i : ShelfModel.Sample), q12 (q19.run i) ≤ q14 (q19.run i)) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q19.stage)
                         (@Transfer.tr_std q19.stage ℝ 0) :); have q148 := (fun (q21 : ShelfModel.Sample → ℝ) (q22 : Rep q19.stage (mesh G) q21) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (mesh G) _ q21 q23 q22 :);
                         have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q24 :); have q146 := (fun (q26 : Reidx q19.stage) (q27 : ∀ (i : ShelfModel.Sample), 0 < q21 (q26.run i)) =>
                         have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q26.stage) (@Transfer.tr_std q26.stage Type ℝ) :);
                         have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) q28 (@Transfer.tr_std q26.stage Type ℝ) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
                         ρ.1.2 → ρ.2) _ _ q29 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (mesh G) _ (fun i => q21 (q26.run i)) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx q22 q26) :);
                         have q65 := (@Transfer.Prog.models_assumeProof q26.stage ((_ : PUnit.{1}) × ℝ) (fun ρ => 0 < ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q4 Transfer.Prog.empty (mesh G)) q34 (fun i => ⟨PUnit.unit, q21
                         (q26.run i)⟩) q27 q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ (fun i => q5 (q10.run (q19.run (q26.run i)))) q65 (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q19) q26) :);
                         have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _ (fun i => q12 (q19.run (q26.run i))) q66 (Rep.reidx (Rep.reidx q13 q19) q26) :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _
                         (Transfer.doneClose _ _ q63) _ q67 :); have q69 := (@Transfer.Prog.models_push q26.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) q54 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                         (GermKit.U.standard Type) Transfer.Prog.empty q4) q35 (fun i => ⟨PUnit.unit, ℝ⟩) (fun (i : ShelfModel.Sample) => Mesh.measure (e := q21 (q26.run i)) (Sigma.mk (β := fun
                         (ρ : (_ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) => ℝ) ⟨Sigma.mk (β := fun (ρ : PUnit.{1}) =>
                         ℝ) PUnit.unit (q21 (q26.run i)), q27 i⟩ (q5 (q10.run (q19.run (q26.run i))))) (q12 (q19.run (q26.run i)))).1.1.2 (q5 (q10.run (q19.run (q26.run i)))) (q12 (q19.run (q26.run i)))) q28 q68 :);
                         have q111 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ c _ (fun i => q2 (q10.run (q19.run (q26.run i)))) q65 (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q19) q26) :); have q112 := (Transfer.Prog.models_push _
                         (fun ρ => ℝ) q4 _ d _ (fun i => q14 (q19.run (q26.run i))) q111 (Rep.reidx (Rep.reidx q15 q19) q26) :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q110) _ q112 :);
                         have q114 := (@Transfer.Prog.models_push q26.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) q54 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) q83 (fun i =>
                         ⟨PUnit.unit, ℝ⟩) (fun (i : ShelfModel.Sample) => Mesh.measure (e := q21 (q26.run i)) (Sigma.mk (β := fun (ρ : (_ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × ℝ) => ℝ) (Sigma.mk (β := fun
                         (ρ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) => ℝ) ⟨Sigma.mk (β := fun (ρ : PUnit.{1}) => ℝ) PUnit.unit (q21 (q26.run i)), q27 i⟩ (q2 (q10.run (q19.run (q26.run i))))) (q14 (q19.run
                         (q26.run i)))).1.1.2 (q2 (q10.run (q19.run (q26.run i)))) (q14 (q19.run (q26.run i)))) q28 q113 :); have q145 := (fun (q31 : ShelfModel.Sample → ℝ → ℝ) (q32 : Rep q26.stage g q31) => have q79 := (fun
                         (q70 : Obj.El q4) (q71 : Reidx q26.stage) (q72 : ShelfModel.Sample → ℝ) (q73 : Rep q71.stage q70 q72) => have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ)
                         (@Transfer.Prog.models_empty q71.stage) (@Transfer.tr_std q71.stage Type ℝ) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) q74
                         (@Transfer.tr_std q71.stage Type ℝ) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q33 _ g _ (fun i => q31 (q71.run i)) q75 (Rep.reidx q32 q71) :); have q77 := (Transfer.Prog.models_push _
                         (fun ρ => ρ.1.1.2) q4 _ q70 _ q72 q76 q73 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q4 q4 g q70) _ q77 :) :); have q80 := (opackOn_rep _ _ (ieval g) _ _ _ (@Transfer.tr_std q26.stage Type ℝ)
                         (@Transfer.tr_std q26.stage Type ℝ) q79 q36 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q33 _ q37 _ (fun i x => q31 i x) q69 q80 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _
                         (@eval._proof_1 q4 q35 q37) _ q81 :); have q136 := (fun (q115 : Obj.El q4) (q116 : Reidx q26.stage) (q117 : ShelfModel.Sample → ℝ) (q118 : Rep q116.stage q115 q117) => have q119 := (@ite_internal q4
                         (a < q115 ∧ q115 ≤ b) instDecidableAnd (ieval g q115) 0 :); have q120 := (@icond._proof_1 q4 (truthData (a < q115 ∧ q115 ≤ b)) (ieval g q115) 0 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type)
                         (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q116.stage) (@Transfer.tr_std q116.stage Type ℝ) :); have q122 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q19) q26) q116 :);
                         have q123 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ (fun i => q5 (q10.run (q19.run (q26.run (q116.run i))))) (@Transfer.Prog.models_empty q116.stage) q122 :); have q124 := (Transfer.Prog.models_push _
                         (fun ρ => ℝ) q4 _ q115 _ q117 q123 q118 :); have q125 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q124 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q115 _ q117
                         (@Transfer.Prog.models_empty q116.stage) q118 :); have q127 := (Rep.reidx (Rep.reidx (Rep.reidx q13 q19) q26) q116 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _ (fun i => q12 (q19.run (q26.run
                         (q116.run i)))) q126 q127 :); have q129 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q128 :); have q130 := (Transfer.rep_truthData _ _ (Transfer.tr_and _ _ _ _ q125 q129) :);
                         have q131 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (truthData (a < q115 ∧ q115 ≤ b)) _ (fun i => q5 (q10.run (q19.run (q26.run (q116.run i)))) < q117 i ∧ q117 i ≤ q12 (q19.run (q26.run
                         (q116.run i)))) q121 q130 :); have q132 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q4 q4 g q115) _ (@Transfer.Prog.models_push _ _ _ q4 _ q115 _ q117 (@Transfer.Prog.models_push _ _ _ q33 _ g _ _
                         (@Transfer.Prog.models_push _ _ _ _ _ q4 _ _ q121 (@Transfer.tr_std q116.stage Type ℝ)) (@Rep.reidx _ q33 _ g q31 q32 q116)) q118) :); have q133 := (@Transfer.Prog.models_push q116.stage
                         ((_ : (_ : PUnit.{1}) × Type) × Prop) (fun ρ => ρ.1.2) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Prop) (fixed Prop) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                         (GermKit.U.standard Type) Transfer.Prog.empty q4) (truthData (a < q115 ∧ q115 ≤ b))) (ieval g q115) (fun i => ⟨⟨PUnit.unit, ℝ⟩, q5 (q10.run (q19.run (q26.run (q116.run i)))) < q117 i ∧ q117 i ≤ q12 (q19.run (q26.run
                         (q116.run i)))⟩) (fun i => q31 (q116.run i) (q117 i)) q131 q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q4 _ 0 _ (fun i => 0) q133 (@Transfer.tr_std q116.stage ℝ 0) :);
                         (Transfer.rep_rewrite _ _ _ q119 _ _ (Transfer.Prog.rep_read _ _ _ _ _ q120 _ q134) :) :); have q137 := (opackOn_rep _ _ (fun t => if a < t ∧ t ≤ b then ieval g t else 0) _ _ (fun (i : ShelfModel.Sample) => fun
                         (t : ℝ) => @ite ℝ (q5 (q10.run (q19.run (q26.run i))) < t ∧ t ≤ q12 (q19.run (q26.run i))) (Classical.propDecidable (q5 (q10.run (q19.run (q26.run i))) < t ∧ t ≤ q12 (q19.run (q26.run i)))) (q31 i t) 0)
                         (@Transfer.tr_std q26.stage Type ℝ) (@Transfer.tr_std q26.stage Type ℝ) q136 q84 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q33 _ q85 _ (fun (i : ShelfModel.Sample) => fun (t : ℝ) => @ite ℝ
                         (q5 (q10.run (q19.run (q26.run i))) < t ∧ t ≤ q12 (q19.run (q26.run i))) (Classical.propDecidable (q5 (q10.run (q19.run (q26.run i))) < t ∧ t ≤ q12 (q19.run (q26.run i)))) (q31 i t) 0) q114 q137 :);
                         have q139 := (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 q4 q83 q85) _ q138 :); have q140 := (Transfer.tr_eq _ _ (heval q35 (ieval g)) (heval q83 fun t =>
                         if a < t ∧ t ≤ b then ieval g t else 0) _ _ q82 q139 :); have q143 := (fun (q141 : ShelfModel.Sample) => q0 (q11 (q19.run (q26.run q141))) (q20 (q26.run q141)) _ (q27 q141) (q31 q141) :);
                         (Transfer.doneBase q26.stage _ (Transfer.finish _ _ q140 q143) :) :); (Transfer.dischargeFixed _ _ q33 _ _ q30 q145 :) :); (Transfer.dischargeProof _ _ _ (id (And.left (mesh_spec G))) _ q25 q146 :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19.stage Type ℝ) q148 :) :); (Transfer.dischargeProof _ _ _ k _ q18 q150 :) :); (Transfer.dischargeFixed _ _ _ _ _
                         (@Transfer.tr_std q10.stage Type ℝ) q151 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage Type ℝ) q153 :) :); (Transfer.dischargeProof _ _ _ h _ q9 q155 :) :); (Transfer.dischargeFixed _ _ _ _ _
                         (@Transfer.tr_std q1 Type ℝ) q156 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q158 :)
                       exact Transfer.doneClose _ _ q160); clear a b c d reval_line_restrict ma mb mc md h k g e w; intro c a h b d k capture capture g)
      rw [Mesh.measure_restrict _ h k]
      congr 1; funext x; congr] at w
  have z := reval_approx_on (G.line c d mc md)
    (g := fun t => if a < t ∧ t ≤ b then g t else 0)
    (f := fun t => if a < t ∧ t ≤ b then f t else 0)
    (by exact fun I => plot_fun fun J r x a_1 => plot_ite (Plot.app (Plot.app (legal_and J) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
          (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty a) J) ‹Plot x›))) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push
          ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) ‹Plot x›) (legal_auto b J)))) (Plot.app (legal_ieval_const g J) ‹Plot x›) (legal_auto 0 J)) (by
                   intro t ht; split; exact e _ (by rw [supp_add]; exact HFinset.mem_union.mpr (.inr ht)); (set_option backward.isDefEq.respectTransparency false in
                                                                                                            have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                            let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                                            have q4 := Tropic.Op.subRow q3 (Tropic.Step.zero q3) (Tropic.Step.zero q3)
                                                                                                            have q5 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 5 (@Tropic.fork q3 0 (fun (x23 : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El
                                                                                                              (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@R.val G 0)) (fun h => Tropic.Step.zero q3))) 0 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El
                                                                                                              (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@R.val G 0)) 5 rfl rfl
                                                                                                            have q6 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 5 (@Tropic.fork q3 0 (fun (x23 : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El
                                                                                                              (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@R.val G 0)) (fun h => Tropic.Step.zero q3))) 1 (Tropic.Step.zero q3) 5 rfl rfl
                                                                                                            have q7 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 q4)
                                                                                                            have q8 := Tropic.Lin.ofZero _ _ false (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@R.val G 0)) _ q7
                                                                                                            let q10 := Tropic.Step.one q3
                                                                                                            have q14 := fun (q12 : Tropic.Good q3 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q12)
                                                                                                            have q17 := fun (q1 : @Not (@AlmostEq (Obj.El (fixed ℝ)) _ _ (v G) 0 (@R.val G 0))) => have q11 := (fun (q9 : @Not (@Tropic.Cmp q3
                                                                                                              (v G) q10 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@R.val G 0)))) => q1 (@Iff.mpr _ _
                                                                                                              (@Iff.refl _) q9) :); have q15 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q11) q14 :);
                                                                                                              (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q8 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q15 :)
                                                                                                            exact Classical.byContradiction q17))
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := instModMassLine ma mb
   let q3 := reval (line G a b ma mb) f
   have q4 := instModMassLine mc md
   let q5 := reval (line G c d mc md) fun t => if a < t ∧ t ≤ b then f t else 0
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Tropic.Step.two q8
   let q10 := R.val q3
   let q11 := R.val q5
   let q12 := Tropic.Op.sub q8 q10 q11
   let q13 := heval (line G c d mc md) fun t => if a < t ∧ t ≤ b then ieval g t else 0
   let q14 := q13 - q11
   let q15 := Tropic.Step.one q8
   let q16 := q13 - q10
   let q17 : (Tropic.Basis q8) := { base := 13, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q14) (Tropic.fork q8 1 (fun h => q15) fun h => q12)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q11) fun h => q10) (Tropic.fork q8 5
     (fun h => q16) fun h => q13)) }
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q17 5 q16 13 rfl rfl) _ _ (Tropic.spot_intro q8 q17 4 q10 13 rfl rfl) _ _ (Tropic.spot_intro q8 q17 6 q13 13 rfl rfl) (Tropic.Op.subRow q8 q13 q10)
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q17 0 q14 13 rfl rfl) _ _ (Tropic.spot_intro q8 q17 3 q11 13 rfl rfl) _ _ (Tropic.spot_intro q8 q17 6 q13 13 rfl rfl) (Tropic.Op.subRow q8 q13 q11)
   have q20 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzNeg _ _ _ q19)
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 _ q12 _ (@Tropic.spot_intro q8 _ 2 q12 13 rfl rfl) q11 _ (@Tropic.spot_intro q8 _ 3 q11 13 rfl rfl) q10 _ (@Tropic.spot_intro q8 _ 4 q10 13 rfl rfl)
     (@Tropic.Op.subRow q8 q10 q11)) _ q20
   have q32 := @Iff.mp _ (¬Tropic.Cmp q8 (v G) q15 q14) (@Iff.refl _) z
   have q45 := Tropic.checked q8 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
   have q47 := fun (q1 : ¬q3 = q5) => have q25 := (fun (q23 : Tropic.Good q8 false false q12) => q1 (@Iff.mpr _ _ (@RTrop.eq G q3 q5) (@Iff.mpr _ _ (@Tropic.Op.eqSub q8 q10 q11) q23)) :); have q28 := (fun (q27 : q10 = q11) => q1
     (@Iff.mpr _ _ (@RTrop.eq G q3 q5) q27) :); have q29 := (Tropic.Op.impApp _ _ (@R.gap G q3 q5) (Iff.mpr (@Iff.refl _) q28) :); have q31 := (fun (q26 : ¬Tropic.Cmp q8 (v G) q15 q12) => @Iff.mp _ (¬¬Grow (v G) 1 (q10 - q11))
     (@Iff.refl _) q29 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q33 := (Tropic.Mag.weak q8 q17 (v G) (v G) q15 (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q8 q17 1 q15 13 rfl rfl) q12 (Tropic.Pack.spot (Nat.pow 13 2))
     (Tropic.spot_intro q8 q17 2 q12 13 rfl rfl) (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q32) (Tropic.Mag.rootMark q8 (v G)) :); have q36 := (fun (q22 : Tropic.Cmp q8 q9 q12 q16) =>
     have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q17 2 q12 13 rfl rfl) _ _ (Tropic.spot_intro q8 q17 5 q16 13 rfl rfl) q22 q25 (Tropic.Mag.twoMark q8 (v G)) :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q17 5 q16 13 rfl rfl) _ _ (Tropic.spot_intro q8 q17 1 q15 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) w) (Tropic.Step.cmp_link _ _ _ _ q22 q25) _ (Tropic.Mag.plus _ _ _ _ q33 _ q34)
     (@Tropic.checked q8 q17 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q35 :) :); have q37 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q17 5 q16 13 rfl rfl) q36 :); have q42 := (fun (q6 : ¬Tropic.Cmp q8 q9 q12 q14) =>
     have q38 := (Tropic.Lin.ofSmall q8 q17 false q12 false q14 (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro q8 q17 0 q14 13 rfl rfl) q6 :); have q39 := (Tropic.Lin.plus q8 q17 false q12 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 5))) q37 (Tropic.Pack.spot (Nat.pow 13 0)) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q12 _ q21) _ q39 :); (Tropic.Lin.finish q8 q17 false q12 false (Tropic.Pack.spot (Nat.pow 13 2))
     (@Tropic.spot_intro q8 _ 2 q12 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.spot
     (Nat.pow 13 0)))) q40 0 (@Tropic.checked q8 q17 _ 13 rfl rfl) q25 :) :); have q43 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) q25 :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q17 2 q12 13 rfl rfl) _ _ (Tropic.spot_intro q8 q17 0 q14 13 rfl rfl) (Classical.byContradiction q42) q25 (Tropic.Mag.twoMark q8 (v G)) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q17 0 q14 13 rfl rfl) _ _ (Tropic.spot_intro q8 q17 1 q15 13 rfl rfl) q32 q43 _ (Tropic.Mag.plus _ _ _ _ q33 _ q44) q45 :); (Tropic.Mag.finish _ _ q46 :)
   exact Classical.byContradiction q47)

theorem reval_line_const (ma mb) (x : G.R) :
    reval (G.line a b ma mb) (fun _ => x) = max (G.res b-G.res a) 0 * x :=
  by rw [reval_const (G.line a b ma mb) x,res_line_mass]

set_option maxHeartbeats 4000000 in
theorem reval_line_id (ma mb) :
    reval (G.line a b ma mb) G.res =
      max (G.res b-G.res a) 0 * ((G.res a + G.res b)/2) := by
  rw [reval_res_on _ (g := fun t => t) (by exact fun I => plot_fun fun J r x a => ‹Plot x›) (fun t e => by (set_option backward.isDefEq.respectTransparency false in
                                                                                                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                            let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                                            let q5 := Tropic.Step.two q4
                                                                                                            let q7 := Tropic.Step.one q4
                                                                                                            have q9 := fun (q6 : Tropic.Good q4 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q6)
                                                                                                            let q11 := Tropic.Op.sub q4 t b
                                                                                                            let q12 := Tropic.Op.sub q4 t a
                                                                                                            let q13 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => b) (Tropic.fork q4 1 (fun h => t)
                                                                                                                                               fun h => q11)) (Tropic.fork q4 3 (fun h => q7) (Tropic.fork q4 4 (fun h => q12) fun h => a)) }
                                                                                                            have q16 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
                                                                                                              (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap
                                                                                                              (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                              (Nat.pow 11 1)))))) 11 rfl rfl
                                                                                                            have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q13 2 q11 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 0 b 11 rfl rfl) _ _
                                                                                                              (Tropic.spot_intro q4 q13 1 t 11 rfl rfl) (Tropic.Op.subRow q4 t b)
                                                                                                            have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 q12 _
                                                                                                              (@Tropic.spot_intro q4 q13 4 q12 11 rfl rfl) a _ (@Tropic.spot_intro q4 q13 5 a 11 rfl rfl) t _
                                                                                                              (Tropic.spot_intro q4 q13 1 t 11 rfl rfl) (@Tropic.Op.subRow q4 t a))) _ q20
                                                                                                            have q27 := Tropic.Lin.ofZero _ _ false t _ (@Tropic.Lin.rzNeg q4 q13 _ q20)
                                                                                                            have q28 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                              (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))
                                                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                              (Tropic.Pack.spot (Nat.pow 11 1)) 1))) 11 rfl rfl
                                                                                                            have q41 := fun (q39 : ¬Tropic.Good q4 true false q12) => Iff.mp (Tropic.Op.ltNot q4 a t) (And.left (@line_supp _ _ _ ma mb _ e))
                                                                                                              (@Iff.mpr _ _ (@Tropic.Op.leSub q4 t a) (@Tropic.Step.sign_cover q4 q12 q39))
                                                                                                            have q42 := Tropic.Lin.ofGood q4 q13 true q11 false q12 (Tropic.Pack.spot (Nat.pow 11 4))
                                                                                                              (Tropic.spot_intro q4 q13 4 q12 11 rfl rfl) (Classical.byContradiction q41)
                                                                                                            have q54 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
                                                                                                              (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap
                                                                                                              (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                              (Nat.pow 11 2)))))) 11 rfl rfl
                                                                                                            have q56 := fun (q1 : ¬Mod G t) => have q18 := (fun (q2 : Tropic.Cmp q4 q5 t b) => have q10 := (Tropic.Step.cmp_link _ _ _ _ q2
                                                                                                              (Tropic.Step.cmp_z q4 (v G) t q7 q1) :); have q14 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 0 b 11 rfl rfl) _ _
                                                                                                              (Tropic.spot_intro q4 q13 3 q7 11 rfl rfl) mb q10 (Tropic.Mag.rootMark q4 (v G)) :); have q15 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                              (Tropic.spot_intro q4 q13 1 t 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 0 b 11 rfl rfl) q2 (Tropic.Step.cmp_z q4 (v G) t q7 q1)
                                                                                                              (Tropic.Mag.twoMark q4 (v G)) :); have q17 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 3 q7 11 rfl rfl) _ _
                                                                                                              (Tropic.spot_intro q4 q13 1 t 11 rfl rfl) q1 q9 _ (Tropic.Mag.plus _ _ _ _ q14 _ q15) q16 :); (Tropic.Mag.finish _ _ q17 :) :);
                                                                                                              have q24 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q13 0 b 11 rfl rfl) q18 :); have q30 := (fun
                                                                                                              (q23 : ¬Tropic.Cmp q4 q5 t q11) => have q25 := (Tropic.Lin.ofSmall q4 q13 false t false q11 (Tropic.Pack.spot (Nat.pow 11 2))
                                                                                                              (Tropic.spot_intro q4 q13 2 q11 11 rfl rfl) q23 :); have q26 := (Tropic.Lin.plus q4 q13 false t (Tropic.Pack.spot
                                                                                                              (Nat.pow 11 0)) q24 (Tropic.Pack.spot (Nat.pow 11 2)) q25 :); (Tropic.Lin.finish _ _ _ _ false _
                                                                                                              (Tropic.spot_intro q4 q13 1 t 11 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q27 _ q26) 0 q28 (Tropic.Step.cmp_z q4
                                                                                                              (v G) t q7 q1) :) :); have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) (Tropic.Step.cmp_z q4
                                                                                                              (v G) t q7 q1) :); have q36 := (fun (q22 : Tropic.Promo q4 false q11 a) => have q32 := (Tropic.Step.cmp_link _ q5 _ _
                                                                                                              (Tropic.Step.promo_cmp _ _ _ _ q22) q31 :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 5 a 11 rfl rfl) _ _
                                                                                                              (Tropic.spot_intro q4 q13 3 q7 11 rfl rfl) ma q32 (Tropic.Mag.rootMark q4 (v G)) :); have q34 := (Tropic.Mag.plus _ _ _ _ q33 _
                                                                                                              (@Tropic.Mag.plus q4 q13 _ _ (@Tropic.Mag.weak q4 q13 _ q5 t _ (Tropic.spot_intro q4 q13 1 t 11 rfl rfl) q11 _
                                                                                                              (Tropic.spot_intro q4 q13 2 q11 11 rfl rfl) (Classical.byContradiction q30) (Tropic.Step.cmp_z q4 (v G) t q7 q1)
                                                                                                              (Tropic.Mag.twoMark q4 (v G))) _ (@Tropic.Mag.weak q4 q13 _ q5 q11 _ (Tropic.spot_intro q4 q13 2 q11 11 rfl rfl) a _
                                                                                                              (Tropic.spot_intro q4 q13 5 a 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q22) q31 (Tropic.Mag.twoMark q4 (v G)))) :);
                                                                                                              have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 3 q7 11 rfl rfl) _ _
                                                                                                              (Tropic.spot_intro q4 q13 1 t 11 rfl rfl) q1 q9 _ q34 (@Tropic.checked q4 q13 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q35 :) :);
                                                                                                              have q37 := (Tropic.Lin.ofNotPromo q4 q13 q11 false a (Tropic.Pack.spot (Nat.pow 11 5))
                                                                                                              (Tropic.spot_intro q4 q13 5 a 11 rfl rfl) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q21)
                                                                                                              (Tropic.Pack.spot (Nat.pow 11 5)) q37 :); have q48 := (fun (q45 : Tropic.Good q4 true false q11) =>
                                                                                                              have q46 := (Tropic.Step.sign_zero _ _ q45 (@Iff.mp _ _ (@Tropic.Op.leSub q4 t b) (@And.right _ _
                                                                                                              (@line_supp _ _ _ ma mb _ e))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) (Tropic.Step.cmp_z q4
                                                                                                              (v G) t q7 q1) q46 :) :); have q50 := (fun (q19 : ¬Tropic.Promo q4 true q11 b) => have q43 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                              (Tropic.spot_intro q4 q13 0 b 11 rfl rfl) q19 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) q42
                                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q43 :); (Tropic.Lin.finish q4 q13 true q11 false (Tropic.Pack.spot
                                                                                                              (Nat.pow 11 2)) (Tropic.spot_intro q4 q13 2 q11 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 5)))
                                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
                                                                                                              (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.spot (Nat.pow 11 5)))
                                                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))))
                                                                                                              (Tropic.Lin.plus _ _ _ _ _ q38 _ q44) 0 (@Tropic.checked q4 q13 _ 11 rfl rfl) q48 :) :);
                                                                                                              have q51 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q50) :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                              (Tropic.spot_intro q4 q13 1 t 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 2 q11 11 rfl rfl) (Classical.byContradiction q30)
                                                                                                              (Tropic.Step.cmp_z q4 (v G) t q7 q1) (Tropic.Mag.rootMark q4 q5) :); have q53 := (Tropic.Mag.weak _ _ _ q5 _ _
                                                                                                              (Tropic.spot_intro q4 q13 2 q11 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 0 b 11 rfl rfl) q51 q31 (Tropic.Mag.rootMark q4 q5) :);
                                                                                                              have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 0 b 11 rfl rfl) _ _
                                                                                                              (Tropic.spot_intro q4 q13 1 t 11 rfl rfl) q18 (Tropic.Step.cmp_link _ q5 _ _ q51 q31) _
                                                                                                              (Tropic.Mag.plus _ _ _ _ q52 _ q53) q54 :); (Tropic.Mag.finish _ _ q55 :)
                                                                                                            exact Classical.byContradiction q56))]
  obtain ⟨x,h,k⟩ : ∃ x, |x - (a+b)/2| ≤ G.mesh ∧
      heval (G.line a b ma mb) (fun t => t) = mass (G.line a b ma mb) * x := by
    unfold line; (suffices q0 : ∀ {x6 : ℝ}, ∀ {x7 : ℝ}, ∀ (capture : ℝ), ∀ (x9 : 0 < capture), @Exists ℝ (fun (x : ℝ) => @And (@LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (x - (x6 + x7) / Nat.cast (nat_lit 2))) capture)
                    (@Eq ℝ (@FMeasure.eval ℝ (@Mesh.measure capture (tickMeasure._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, x9⟩, x6⟩, x7⟩) x6 x7) (fun t => t)) (@HMul.hMul ℝ ℝ ℝ _ (@FMeasure.mass ℝ (@Mesh.measure capture (tickMeasure._proof_1
                    ⟨⟨⟨⟨PUnit.unit, capture⟩, x9⟩, x6⟩, x7⟩) x6 x7)) x))) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     let q4 := fixed ℝ
                     let q9 := mesh G
                     have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     let q20 := (a + b) / 2
                     have q32 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (a + b) 2
                     have q45 := And.left (mesh_spec G)
                     let q46 := tickMeasure q45 a b
                     let q47 := HFinset.pred (supp q46)
                     let q48 := opackOn q47 fun t => t
                     let q63 := Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q4 Transfer.Prog.empty q9
                     have q75 := fun (q50 : ShelfModel.Stage) => have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q50) (@Transfer.tr_std q50 ℝ 0) :); have q73 := (fun
                       (q51 : ShelfModel.Sample → ℝ) (q52 : Rep q50 q9 q51) => have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q9 _ q51 q53 q52 :); have q55 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q54 :);
                       have q72 := (fun (q56 : Reidx q50) (q57 : ∀ (i : ShelfModel.Sample), 0 < q51 (q56.run i)) => have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q9 _ (fun i => q51 (q56.run i))
                       (@Transfer.Prog.models_empty q56.stage) (Rep.reidx q52 q56) :); have q64 := (@Transfer.Prog.models_assumeProof q56.stage ((_ : PUnit.{1}) × ℝ) (fun ρ => 0 < ρ.2) _ q63 q45 (fun i => ⟨PUnit.unit, q51
                       (q56.run i)⟩) q57 q62 :); have q70 := (fun (q58 : ShelfModel.Sample → ℝ) (q59 : Rep q56.stage a q58) => have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q58 q64 q59 :); have q68 := (fun
                       (q60 : ShelfModel.Sample → ℝ) (q61 : Rep q56.stage b q60) => have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _ q60 q65 q61 :); have q67 := (Transfer.Prog.fits _ (fun ρ => FMeasure ℝ) (fun ρ =>
                       Mesh.measure ρ.1.1.2 ρ.1.2 ρ.2) _ (HMeasure q4) _ q66 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q56.stage)
                       (@Transfer.tr_std q56.stage Type ℝ))) :); (Transfer.doneBase q56.stage _ q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56.stage Type ℝ) q68 :) :); (Transfer.dischargeFixed _ _ _ _ _
                       (@Transfer.tr_std q56.stage Type ℝ) q70 :) :); (Transfer.dischargeProof _ _ _ q45 _ q55 q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 Type ℝ) q73 :)
                     have q111 := fun (q1 : ShelfModel.Stage) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q109 := (fun
                       (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 a q2) => have q107 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 b q5) => have q105 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q1 q9 q7) =>
                       have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q9 _ q7 q10 q8 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q11 :); have q103 := (fun (q13 : Reidx q1)
                       (q14 : ∀ (i : ShelfModel.Sample), 0 < q7 (q13.run i)) => have q97 := (fun (q15 : Obj.El q4) (q16 : Reidx q13.stage) (q17 : ShelfModel.Sample → ℝ) (q18 : Rep q16.stage q15 q17) => let q21 := (q15 - q20 :);
                       have q22 := (@internal_abs ℝ Real.linearOrder Real.instAddGroup q21 :); have q30 := (fun (q23 : ShelfModel.Stage) => have q28 := (fun (q24 : ShelfModel.Sample → ℝ) (q25 : Rep q23 q21 q24) =>
                       have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q21 _ q24 (@Transfer.Prog.models_empty q23) q25 :); have q27 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q4 _ q26
                       (@Transfer.tr_std q23 Type ℝ) :); (Transfer.doneBase q23 _ q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 Type ℝ) q28 :) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q15 _ q17
                       (@Transfer.Prog.models_empty q16.stage) q18 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ (fun i => q2 (q13.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx
                       (Rep.reidx q3 q13) q16) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _ (fun i => q5 (q13.run (q16.run i))) q33 (Rep.reidx (Rep.reidx q6 q13) q16) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _
                       (@instAddHy._proof_1 ℝ Real.instAdd a b) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (a + b) _ (fun i => q2 (q13.run (q16.run i)) + q5 (q13.run (q16.run i)))
                       (@Transfer.Prog.models_empty q16.stage) q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 2 _ (fun i => Nat.cast 2) q36 (@Transfer.tr_std q16.stage ℝ (Nat.cast 2)) :);
                       have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q20 _ (fun i => (q2 (q13.run (q16.run i)) + q5 (q13.run (q16.run i))) / Nat.cast 2) q31 (Transfer.Prog.rep_read _ _ _ _ _ q32 _ q37) :);
                       have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q15 q20) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q21 _ (fun i => q17 i - (q2 (q13.run (q16.run i)) + q5
                       (q13.run (q16.run i))) / Nat.cast 2) (@Transfer.Prog.models_empty q16.stage) q39 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q30) _ q40 :); have q42 := (Transfer.Prog.models_push _
                       (fun ρ => ℝ) q4 _ (|q21|) _ (fun i => |q17 i - (q2 (q13.run (q16.run i)) + q5 (q13.run (q16.run i))) / Nat.cast 2|) (@Transfer.Prog.models_empty q16.stage) (Transfer.rep_rewrite _ _ _ q22 _ _ q41) :);
                       have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q9 _ (fun i => q7 (q13.run (q16.run i))) q42 (Rep.reidx (Rep.reidx q8 q13) q16) :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                       ρ.1.2 ≤ ρ.2) _ _ q43 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q16.stage) (@Transfer.tr_std q16.stage Type ℝ) :);
                       have q77 := (fun (q76 : ShelfModel.Sample) => q14 (q16.run q76) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q9 _ (fun i => q7 (q13.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage)
                       (Rep.reidx (Rep.reidx q8 q13) q16) :); have q79 := (@Transfer.Prog.models_assumeProof q16.stage ((_ : PUnit.{1}) × ℝ) (fun ρ => 0 < ρ.2) _ q63 q45 (fun i => ⟨PUnit.unit, q7 (q13.run (q16.run i))⟩) q77 q78 :);
                       have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ (fun i => q2 (q13.run (q16.run i))) q79 (Rep.reidx (Rep.reidx q3 q13) q16) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _ (fun i => q5
                       (q13.run (q16.run i))) q80 (Rep.reidx (Rep.reidx q6 q13) q16) :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q75) _ q81 :); have q83 := (@Transfer.Prog.models_push q16.stage
                       ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure q4) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) q46 (fun i => ⟨PUnit.unit, ℝ⟩) (fun
                       (i : ShelfModel.Sample) => Mesh.measure (e := q7 (q13.run (q16.run i))) (Sigma.mk (β := fun (ρ : (_ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × ℝ) => ℝ) (Sigma.mk (β := fun
                       (ρ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) => ℝ) ⟨Sigma.mk (β := fun (ρ : PUnit.{1}) => ℝ) PUnit.unit (q7 (q13.run (q16.run i))), q14 (q16.run i)⟩ (q2 (q13.run (q16.run i)))) (q5 (q13.run
                       (q16.run i)))).1.1.2 (q2 (q13.run (q16.run i))) (q5 (q13.run (q16.run i)))) q49 q82 :); have q88 := (fun (q84 : Obj.El q4) (q85 : Reidx q16.stage) (q86 : ShelfModel.Sample → ℝ) (q87 : Rep q85.stage q84 q86) => q87 :);
                       have q89 := (opackOn_rep _ _ (fun t => t) _ _ (fun i t => t) (@Transfer.tr_std q16.stage Type ℝ) (@Transfer.tr_std q16.stage Type ℝ) q88 q47 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ)
                       (Arr q4 q4) _ q48 _ (fun i t => t) q83 q89 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 q4 q46 q48) _ q90 :); have q92 := (@instMulHy._proof_1 ℝ Real.instMul (mass q46) q15 :);
                       have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (@mass._proof_1 q4 q46) _ q83 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (mass q46) _ (fun (i : ShelfModel.Sample) => FMeasure.mass (Mesh.measure
                       (e := q7 (q13.run (q16.run i))) (Sigma.mk (β := fun (ρ : (_ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × ℝ) => ℝ) (Sigma.mk (β := fun
                       (ρ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) => ℝ) (⟨Sigma.mk (β := fun (ρ : PUnit.{1}) => ℝ) PUnit.unit (q7 (q13.run (q16.run i))), q14
                       (q16.run i)⟩ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) (q2 (q13.run (q16.run i)))) (q5 (q13.run (q16.run i)))).1.1.2 (q2 (q13.run (q16.run i))) (q5 (q13.run (q16.run i)))))
                       (@Transfer.Prog.models_empty q16.stage) q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q15 _ q17 q94 q18 :); have q96 := (Transfer.tr_eq _ _ (heval q46 fun t => t) _ _ _ q91
                       (Transfer.Prog.rep_read _ _ _ _ _ q92 _ q95) :); (Transfer.tr_and _ _ _ _ q44 q96 :) :); have q98 := (@Transfer.tr_ex q13.stage q4 (fun i => ℝ) (fun x => |x - q20| ≤ q9 ∧ (heval q46 fun t => t) = mass q46 * x) (fun
                       (i : ShelfModel.Sample) (x : ℝ) => |x - (q2 (q13.run i) + q5 (q13.run i)) / Nat.cast (nat_lit 2)| ≤ q7 (q13.run i) ∧ ((Mesh.measure (e := q7 (q13.run i)) (Sigma.mk (β := fun
                       (ρ : (_ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) => ℝ) (⟨Sigma.mk (β := fun (ρ : PUnit.{1}) =>
                       ℝ) PUnit.unit (q7 (q13.run i)), q14 i⟩ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) (q2 (q13.run i))) (q5 (q13.run i))).1.1.2 (q2 (q13.run i)) (q5 (q13.run i))).eval fun (t : ℝ) =>
                       t) = FMeasure.mass (Mesh.measure (e := q7 (q13.run i)) (Sigma.mk (β := fun (ρ : (_ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × ℝ) => ℝ) (Sigma.mk (β := fun
                       (ρ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) => ℝ) (⟨Sigma.mk (β := fun (ρ : PUnit.{1}) => ℝ) PUnit.unit (q7 (q13.run i)), q14 i⟩ : { ρ : (_ : PUnit.{1}) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 })
                       (q2 (q13.run i))) (q5 (q13.run i))).1.1.2 (q2 (q13.run i)) (q5 (q13.run i))) * x) (@Transfer.tr_std q13.stage Type ℝ) q97 :); have q101 := (fun (q99 : ShelfModel.Sample) => @q0 (q2 (q13.run q99)) (q5 (q13.run q99)) _
                       (q14 q99) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q98 q101) :) :); (Transfer.dischargeProof _ _ _ (id (And.left (mesh_spec G))) _ q12 q103 :) :); (Transfer.dischargeFixed _ _ _ _ _
                       (@Transfer.tr_std q1 Type ℝ) q105 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q107 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q109 :)
                     exact Transfer.doneClose _ _ q111); clear a b reval_line_id ma mb; intro a b capture capture); exact Mesh.measure_id _
  have hx : G.Mod x := by (set_option backward.isDefEq.respectTransparency false in
                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                           let q5 := mesh G
                           have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (And.left (mesh_spec G)) (Tropic.Step.of_zero q4 q5 true q2)
                           have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                           let q9 := x - (a + b) / 2
                           let q10 := Tropic.Op.sub q4 |q9| q5
                           let q11 := Tropic.Op.sub q4 |q9| (Tropic.Op.neg q4 q9)
                           let q12 : (Tropic.Basis q4) := { base := 43, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => x) fun h => q5)) (Tropic.fork q4 4
                                                              (Tropic.fork q4 3 (fun h => q10) fun h => a) (Tropic.fork q4 5 (fun h => b) fun h => a + b))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => (a + b) / 2) (Tropic.fork q4 8
                             (fun h => q9) fun h => Tropic.Op.neg q4 q9)) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => Tropic.Step.zero q4) fun h => q11) (Tropic.fork q4 12 (fun h => |q9|) fun h => Tropic.Op.sub q4 |q9| q9))) }
                           have q13 := Tropic.spot_intro q4 q12 0 (Tropic.Step.one q4) 43 rfl rfl
                           have q14 := @Iff.mp _ (¬Tropic.Cmp q4 (v G) (Tropic.Step.one q4) q5) (Iff.refl (¬Grow (v G) 1 q5)) (And.right (mesh_spec G))
                           have q15 := Tropic.Mag.strong _ _ (v G) _ _ _ (Tropic.spot_intro q4 q12 2 q5 43 rfl rfl) _ _ q13 q14 q7
                           let q17 := Tropic.Step.two q4
                           have q18 := Tropic.spot_intro q4 q12 7 ((a + b) / 2) 43 rfl rfl
                           have q19 := Tropic.Op.flipMul q4 (a + b) (Tropic.Op.inv q4 2) ((a + b) / 2) (Tropic.Op.divRow q4 (a + b) 2)
                           have q20 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q4 2)
                           have q21 := Tropic.Lin.rscale _ _ _ _ q18 _ _ (Tropic.spot_intro q4 q12 6 (a + b) 43 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q19 q20)
                           have q22 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 q9 _ (@Tropic.spot_intro q4 q12 8 q9 43 rfl rfl) _ _ q18 x _ (Tropic.spot_intro q4 q12 1 x 43 rfl rfl)
                             (@Tropic.Op.subRow q4 x _))) 2
                           have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 a _ (@Tropic.spot_intro q4 q12 4 a 43 rfl rfl) b _ (@Tropic.spot_intro q4 q12 5 b 43 rfl rfl) _ _
                             (@Tropic.spot_intro q4 q12 6 _ 43 rfl rfl) rfl)) _ (Tropic.Lin.rzPlus _ _ _ q21 _ q22)
                           have q24 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 q11 _ (@Tropic.spot_intro q4 q12 11 q11 43 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 9 _ 43 rfl rfl) _ _
                             (@Tropic.spot_intro q4 q12 12 _ 43 rfl rfl) (@Tropic.Op.subRow q4 _ _))) 2
                           have q25 := Tropic.Lin.rzPlus _ _ _ q24 _ (@Tropic.Lin.rzTimes q4 q12 _ (@Tropic.Lin.radd q4 q12 q10 _ (Tropic.spot_intro q4 q12 3 q10 43 rfl rfl) q5 _ (Tropic.spot_intro q4 q12 2 q5 43 rfl rfl) _ _
                             (@Tropic.spot_intro q4 q12 12 _ 43 rfl rfl) (@Tropic.Op.subRow q4 _ q5)) 2)
                           have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 9 _ 43 rfl rfl) q9 _ (@Tropic.spot_intro q4 q12 8 q9 43 rfl rfl) _ _
                             (@Tropic.spot_intro q4 q12 10 _ 43 rfl rfl) (@Tropic.Op.negRow q4 q9)) 2) _ q25
                           have q27 := Tropic.Lin.ofZero _ _ false x _ (Tropic.Lin.rzPlus _ _ _ q23 _ q26)
                           have q28 := Tropic.spot_intro q4 q12 10 (Tropic.Step.zero q4) 43 rfl rfl
                           have q29 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.Lin.ofGood _ _ false x false _ _ q28 rfl) 2
                           have q51 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 9 _ 43 rfl rfl) q9 _ (@Tropic.spot_intro q4 q12 8 q9 43 rfl rfl) _ _ q28 (@Tropic.Op.negRow q4 q9)) _
                             (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 13 _ 43 rfl rfl) q9 _ (@Tropic.spot_intro q4 q12 8 q9 43 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 12 _ 43 rfl rfl)
                             (@Tropic.Op.subRow q4 _ q9)))
                           have q52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 q11 _ (Tropic.spot_intro q4 q12 11 q11 43 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 9 _ 43 rfl rfl) _ _
                             (@Tropic.spot_intro q4 q12 12 _ 43 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.rzTimes q4 q12 _ (@Tropic.Lin.radd q4 q12 q10 _ (Tropic.spot_intro q4 q12 3 q10 43 rfl rfl) q5 _
                             (Tropic.spot_intro q4 q12 2 q5 43 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 12 _ 43 rfl rfl) (@Tropic.Op.subRow q4 _ q5)) 2)
                           have q53 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q51 _ q52)
                           have q54 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q4)
                           have q55 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ q28 (Tropic.Step.of_zero _ _ false q54)
                           have q56 := Tropic.Lin.plus _ _ _ _ _ q53 (Tropic.Pack.spot (Nat.pow 43 10)) q55
                           have q59 := @Iff.mp _ (Tropic.Good q4 true true q10) (Tropic.Op.leSub q4 (|q9|) q5) h
                           have q60 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q4 q12 3 q10 43 rfl rfl) q59
                           have q61 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))) q60 2
                           have q62 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q4 q12 13 _ 43 rfl rfl) (@Tropic.Op.maxX q4 q9 _)
                           have q63 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 13)) q62 _ q61
                           have q85 := Tropic.Lin.ofGood _ _ true q10 false _ _ (Tropic.spot_intro q4 q12 11 q11 43 rfl rfl) (@Tropic.Op.maxY q4 q9 _)
                           have q86 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q4 q12 13 _ 43 rfl rfl) (@Tropic.Op.maxX q4 q9 _)
                           have q87 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 13)) q86 (Tropic.Pack.spot (Nat.pow 43 11)) q85
                           have q88 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q28 (Tropic.Step.of_zero _ _ false q54)
                           have q89 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q12 _ q10 _ (Tropic.Lin.rzPlus _ _ _ q51 _ q52)) (Tropic.Pack.spot (Nat.pow 43 10)) q88
                           have q99 := @Iff.mp _ (¬Tropic.Cmp q4 (v G) (Tropic.Step.one q4) (mass (line G a b ma mb) - max (b - a) 0)) (@Iff.refl _) (line_mass_approx ma mb)
                           have q100 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 43 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))))))) 43 rfl rfl
                           have q102 := fun (q1 : ¬Mod G x) => have q32 := (fun (q30 : Tropic.Cmp q4 q17 x q5) => have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ (Tropic.spot_intro q4 q12 1 x 43 rfl rfl) q1 (@Tropic.Step.cmp_z q4 _ _ _
                             (@Iff.mp _ _ (@Iff.refl _) (@line_mass_approx G a b ma mb))) _ (@Tropic.Mag.plus q4 q12 _ _ q15 _ (@Tropic.Mag.weak q4 q12 _ q17 x _ (Tropic.spot_intro q4 q12 1 x 43 rfl rfl) q5 _
                             (Tropic.spot_intro q4 q12 2 q5 43 rfl rfl) q30 (@Tropic.Step.cmp_z q4 _ x _ q1) (@Tropic.Mag.twoMark q4 _))) (@Tropic.checked q4 q12 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q31 :) :);
                             have q33 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q12 2 q5 43 rfl rfl) q32 :); have q34 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))) q33 2 :);
                             have q35 := (Tropic.Lin.plus _ _ _ _ _ q27 _ (Tropic.Lin.plus _ _ _ _ _ q29 _ q34) :); have q37 := (Tropic.Step.cmp_z q4 (v G) x (Tropic.Step.one q4) q1 :); have q41 := (fun (q36 : Tropic.Cmp q4 q17 x a) =>
                             have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 4 a 43 rfl rfl) _ _ q13 ma (Tropic.Step.cmp_link _ _ _ _ q36 q37) (Tropic.Mag.rootMark q4 (v G)) :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _
                             (Tropic.spot_intro q4 q12 1 x 43 rfl rfl) _ _ (Tropic.spot_intro q4 q12 4 a 43 rfl rfl) q36 q37 (Tropic.Mag.twoMark q4 (v G)) :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _
                             (Tropic.spot_intro q4 q12 1 x 43 rfl rfl) q1 (@Tropic.Step.cmp_z q4 _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@line_mass_approx G a b ma mb))) _ (Tropic.Mag.plus _ _ _ _ q38 _ q39)
                             (@Tropic.checked q4 q12 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q40 :) :); have q42 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q12 4 a 43 rfl rfl) q41 :); have q45 := (fun
                             (q43 : Tropic.Cmp q4 q17 x b) => have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ (Tropic.spot_intro q4 q12 1 x 43 rfl rfl) q1 (@Tropic.Step.cmp_z q4 _ _ _ (@Iff.mp _ _ (@Iff.refl _)
                             (@line_mass_approx G a b ma mb))) _ (@Tropic.Mag.plus q4 q12 _ _ (@Tropic.Mag.weak q4 q12 _ _ b _ (Tropic.spot_intro q4 q12 5 b 43 rfl rfl) _ _ q13 mb (@Tropic.Step.cmp_link q4 q17 x b q43 q37)
                             (Tropic.Mag.rootMark q4 (v G))) _ (@Tropic.Mag.weak q4 q12 _ q17 x _ (Tropic.spot_intro q4 q12 1 x 43 rfl rfl) b _ (Tropic.spot_intro q4 q12 5 b 43 rfl rfl) q43 q37 (Tropic.Mag.twoMark q4 (v G))))
                             (@Tropic.checked q4 q12 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q44 :) :); have q46 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q12 5 b 43 rfl rfl) q45 :);
                             have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 4)) q42 (Tropic.Pack.spot (Nat.pow 43 5)) q46 :); have q73 := (fun (q48 : Tropic.Cmp q4 q17 x q11) => have q49 := (Tropic.Mag.weak _ _ _ _ _ _
                             (Tropic.spot_intro q4 q12 1 x 43 rfl rfl) _ _ (Tropic.spot_intro q4 q12 11 q11 43 rfl rfl) q48 q37 (Tropic.Mag.twoMark q4 (v G)) :); have q67 := (fun (q65 : Tropic.Good q4 true true q11) =>
                             have q66 := (Tropic.Step.sign_zero _ q11 (@Tropic.Op.maxY q4 q9 _) q65 :); (Tropic.Step.cmp_link _ _ _ _ q48 q37 q66 :) :); have q69 := (fun (q50 : ¬Tropic.Cmp q4 q17 q11 q5) =>
                             have q57 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q12 2 q5 43 rfl rfl) q50 :); have q58 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))) q57 2 :);
                             have q64 := (Tropic.Lin.plus _ _ _ _ _ q56 _ (Tropic.Lin.plus _ _ _ _ _ q58 _ q63) :); (Tropic.Lin.finish q4 q12 true q11 true (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.spot_intro q4 q12 11 q11 43 rfl rfl)
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 43 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 43 12)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 43 12))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12)))) 2)))
                             (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.times
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))) 2)))) q64 0 (@Tropic.checked q4 q12 _ 43 rfl rfl) q67 :) :); have q70 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 11 q11 43 rfl rfl) _ _
                             (Tropic.spot_intro q4 q12 2 q5 43 rfl rfl) (Classical.byContradiction q69) (Tropic.Step.cmp_link _ _ _ _ q48 q37) (Tropic.Mag.twoMark q4 (v G)) :); have q71 := (Tropic.Mag.plus _ _ _ _ q15 _
                             (Tropic.Mag.plus _ _ _ _ q49 _ q70) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ (Tropic.spot_intro q4 q12 1 x 43 rfl rfl) q1 (@Tropic.Step.cmp_z q4 _ _ _ (@Iff.mp _ _ (@Iff.refl _)
                             (@line_mass_approx G a b ma mb))) _ q71 (@Tropic.checked q4 q12 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q72 :) :); have q74 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                             (Tropic.spot_intro q4 q12 11 q11 43 rfl rfl) q73 :); have q75 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 11)) q74 2 :); have q80 := (fun (q16 : ¬Tropic.Cmp q4 q17 x q10) =>
                             have q76 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q12 3 q10 43 rfl rfl) q16 :); have q77 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))) q76 2 :);
                             have q78 := (Tropic.Lin.plus _ _ _ _ _ q47 _ (Tropic.Lin.plus _ _ _ _ _ q75 _ q77) :); (Tropic.Lin.finish q4 q12 false x false (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.spot_intro q4 q12 1 x 43 rfl rfl)
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.Pack.spot (Nat.pow 43 5)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 7)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                             (Nat.pow 43 6)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.spot (Nat.pow 43 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 43 1))))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 43 10)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 43 12))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 43 12)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 10)) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))) 2))) (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 11)) 2) (Tropic.Pack.times (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 43 3))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q78) 1 (@Tropic.checked q4 q12 _ 43 rfl rfl) q37 :) :); have q81 := (Tropic.Mag.weak _ _ _ _ _ _
                             (Tropic.spot_intro q4 q12 1 x 43 rfl rfl) _ _ (Tropic.spot_intro q4 q12 3 q10 43 rfl rfl) (Classical.byContradiction q80) q37 (Tropic.Mag.twoMark q4 (v G)) :); have q93 := (fun
                             (q91 : Tropic.Good q4 true false q10) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q80) q37 (Tropic.Step.sign_zero _ _ q91 q59) :); have q95 := (fun (q82 : ¬Tropic.Cmp q4 q17 q10 q5) =>
                             have q83 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q12 2 q5 43 rfl rfl) q82 :); have q84 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))) q83 2 :);
                             have q90 := (Tropic.Lin.plus _ _ _ _ _ q89 _ (Tropic.Lin.plus _ _ _ _ _ q84 _ q87) :); (Tropic.Lin.finish q4 q12 true q10 false (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.spot_intro q4 q12 3 q10 43 rfl rfl)
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 43 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 43 12)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 43 12))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12)))) 2)))
                             (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.spot
                             (Nat.pow 43 11))))) q90 1 (@Tropic.checked q4 q12 _ 43 rfl rfl) q93 :) :); have q96 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q80) q37 :); have q97 := (Tropic.Mag.weak _ _ _ _ _ _
                             (Tropic.spot_intro q4 q12 3 q10 43 rfl rfl) _ _ (Tropic.spot_intro q4 q12 2 q5 43 rfl rfl) (Classical.byContradiction q95) q96 (Tropic.Mag.twoMark q4 (v G)) :); have q98 := (Tropic.Mag.plus _ _ _ _ q15 _
                             (Tropic.Mag.plus _ _ _ _ q81 _ q97) :); have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ (Tropic.spot_intro q4 q12 1 x 43 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q99) _ q98 q100 :);
                             (Tropic.Mag.finish _ _ q101 :)
                           exact Classical.byContradiction q102)
  have e : G.res x = (G.res a + G.res b)/2 := by (set_option backward.isDefEq.respectTransparency false in
                                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                  let q3 := (res G a + res G b) / 2
                                                  have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                  let q7 := Tropic.Step.two q6
                                                  let q8 := @Tropic.Op.sub q6 (R.val (res G x)) (@HDiv.hDiv (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (R.val (res G a + res G b)) (@R.val G 2))
                                                  let q9 := x - (a + b) / 2
                                                  let q10 := Tropic.Op.sub q6 |q9| q9
                                                  let q11 := mesh G
                                                  let q12 := Tropic.Op.sub q6 |q9| q11
                                                  let q13 := @Tropic.Basis.mk q6 61 (@Tropic.fork q6 10 (@Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => b - R.val (res G b)) fun h => Tropic.Step.one q6) (Tropic.fork q6 2
                                                    (fun h => q8) (Tropic.fork q6 3 (fun h => R.val (res G a)) fun h => R.val (res G b)))) (@Tropic.fork q6 7 (@Tropic.fork q6 5 (fun h => R.val (res G a) + R.val (res G b)) (@Tropic.fork q6 6
                                                    (fun (x20 : ℕ) => @HDiv.hDiv (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (R.val (res G a + res G b)) (@R.val G 2)) (fun h => R.val (res G x)))) (Tropic.fork q6 8 (fun h =>
                                                    a) (Tropic.fork q6 9 (fun h => b) fun h => a + b)))) (Tropic.fork q6 16 (Tropic.fork q6 13 (Tropic.fork q6 11 (fun h => (a + b) / 2) (Tropic.fork q6 12 (fun h => q9) fun h => x))
                                                    (Tropic.fork q6 14 (fun h => q10) (Tropic.fork q6 15 (fun h => |q9|) fun h => q12))) (Tropic.fork q6 19 (Tropic.fork q6 17 (fun h => q11) (Tropic.fork q6 18 (fun h => x - R.val (res G x))
                                                    fun h => a - R.val (res G a))) (Tropic.fork q6 20 (fun h => Tropic.Op.neg q6 q9) (Tropic.fork q6 21 (fun h => Tropic.Step.zero q6) fun h => Tropic.Op.sub q6 |q9| (Tropic.Op.neg q6 q9))))))
                                                  have q14 := Tropic.spot_intro q6 q13 6 (@HDiv.hDiv (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (R.val (res G a + res G b)) (@R.val G 2)) 61 rfl rfl
                                                  have q15 := Tropic.spot_intro q6 q13 5 (R.val (res G a) + R.val (res G b)) 61 rfl rfl
                                                  have q16 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
                                                  have q17 := Tropic.Op.divRow q6 (R.val (res G a) + R.val (res G b)) 2
                                                  have q18 := Tropic.Op.flipMul q6 (R.val (res G a) + R.val (res G b)) (Tropic.Op.inv q6 2) (@HDiv.hDiv (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (R.val (res G a + res G b))
                                                    (@R.val G 2)) q17
                                                  have q19 := Tropic.Lin.rscale _ _ _ _ q14 _ _ q15 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q18 q16)
                                                  have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 3 _ 61 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 4 _ 61 rfl rfl) _ _
                                                    (@Tropic.spot_intro q6 _ 5 _ 61 rfl rfl) rfl) _ (Tropic.Lin.rzNeg _ _ _ q19)
                                                  have q21 := Tropic.spot_intro q6 q13 11 ((a + b) / 2) 61 rfl rfl
                                                  have q22 := Tropic.Op.flipMul q6 (a + b) (Tropic.Op.inv q6 2) ((a + b) / 2) (Tropic.Op.divRow q6 (a + b) 2)
                                                  have q23 := Tropic.Lin.rscale _ _ _ _ q21 _ _ (Tropic.spot_intro q6 q13 10 (a + b) 61 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q22 q16)
                                                  have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 a _ (@Tropic.spot_intro q6 q13 8 a 61 rfl rfl) b _ (@Tropic.spot_intro q6 q13 9 b 61 rfl rfl) _ _
                                                    (@Tropic.spot_intro q6 q13 10 _ 61 rfl rfl) rfl)) _ q23
                                                  have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q13 _ (@Tropic.Lin.radd q6 q13 q8 _ (@Tropic.spot_intro q6 q13 2 q8 61 rfl rfl) _ _ q14 _ _
                                                    (@Tropic.spot_intro q6 q13 7 _ 61 rfl rfl) (@Tropic.Op.subRow q6 _ _)) 2) _ q24
                                                  have q26 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 q9 _ (@Tropic.spot_intro q6 q13 12 q9 61 rfl rfl) _ _ q21 x _
                                                    (@Tropic.spot_intro q6 q13 13 x 61 rfl rfl) (@Tropic.Op.subRow q6 x _))) 2
                                                  have q27 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 q12 _ (@Tropic.spot_intro q6 q13 16 q12 61 rfl rfl) q11 _
                                                    (@Tropic.spot_intro q6 q13 17 q11 61 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 15 _ 61 rfl rfl) (@Tropic.Op.subRow q6 _ q11))) 2
                                                  have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q13 _ (@Tropic.Lin.radd q6 q13 q10 _ (@Tropic.spot_intro q6 q13 14 q10 61 rfl rfl) q9 _
                                                    (@Tropic.spot_intro q6 q13 12 q9 61 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 15 _ 61 rfl rfl) (@Tropic.Op.subRow q6 _ q9)) 2) _ q27
                                                  have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 19 _ 61 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 3 _ 61 rfl rfl) a _
                                                    (@Tropic.spot_intro q6 q13 8 a 61 rfl rfl) (@Tropic.Op.subRow q6 a _))) _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 0 _ 61 rfl rfl) _ _
                                                    (@Tropic.spot_intro q6 q13 4 _ 61 rfl rfl) b _ (@Tropic.spot_intro q6 q13 9 b 61 rfl rfl) (@Tropic.Op.subRow q6 b _)))
                                                  have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q13 _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 18 _ 61 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 7 _ 61 rfl rfl) x _
                                                    (@Tropic.spot_intro q6 q13 13 x 61 rfl rfl) (@Tropic.Op.subRow q6 x _)) 2) _ q29
                                                  have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q26 _ q28) _ q30
                                                  have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q20 _ q25) _ q31
                                                  have q34 := Tropic.spot_intro q6 q13 1 (Tropic.Step.one q6) 61 rfl rfl
                                                  have q37 := fun (q35 : Tropic.Good q6 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q11) (And.left (mesh_spec G))
                                                    (Tropic.Step.of_zero q6 q11 true q35)
                                                  let q40 := R.val q3
                                                  have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 20 _ 61 rfl rfl) q9 _ (@Tropic.spot_intro q6 q13 12 q9 61 rfl rfl) _ _
                                                    (@Tropic.spot_intro q6 q13 21 _ 61 rfl rfl) (@Tropic.Op.negRow q6 q9)) _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 q10 _ (Tropic.spot_intro q6 q13 14 q10 61 rfl rfl) q9 _
                                                    (@Tropic.spot_intro q6 q13 12 q9 61 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 15 _ 61 rfl rfl) (@Tropic.Op.subRow q6 _ q9)))
                                                  have q58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 22 _ 61 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 20 _ 61 rfl rfl) _ _
                                                    (@Tropic.spot_intro q6 q13 15 _ 61 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ (@Tropic.Lin.rzTimes q6 q13 _ (@Tropic.Lin.radd q6 q13 q12 _ (@Tropic.spot_intro q6 q13 16 q12 61 rfl rfl) q11 _
                                                    (Tropic.spot_intro q6 q13 17 q11 61 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 15 _ 61 rfl rfl) (@Tropic.Op.subRow q6 _ q11)) 2)
                                                  have q59 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q57 _ q58)
                                                  have q60 := Tropic.spot_intro q6 q13 21 (Tropic.Step.zero q6) 61 rfl rfl
                                                  have q61 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6))
                                                  have q62 := Tropic.Lin.plus _ _ _ _ _ q59 (Tropic.Pack.spot (Nat.pow 61 21)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q60 q61)
                                                  have q65 := @Iff.mp _ (Tropic.Good q6 true true q12) (Tropic.Op.leSub q6 (|q9|) q11) h
                                                  have q66 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q13 16 q12 61 rfl rfl) q65
                                                  have q67 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 16))) q66 2
                                                  have q68 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q6 q13 22 _ 61 rfl rfl) (@Tropic.Op.maxY q6 q9 _)
                                                  have q69 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 61 22)) q68 _ q67
                                                  have q87 := Tropic.Lin.ofGood _ _ true q12 false _ _ (Tropic.spot_intro q6 q13 14 q10 61 rfl rfl) (@Tropic.Op.maxX q6 q9 _)
                                                  have q88 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q6 q13 22 _ 61 rfl rfl) (@Tropic.Op.maxY q6 q9 _)
                                                  have q89 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 61 14)) q87 (Tropic.Pack.spot (Nat.pow 61 22)) q88
                                                  have q90 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q13 _ q12 _ (Tropic.Lin.rzPlus _ _ _ q57 _ q58)) (Tropic.Pack.spot (Nat.pow 61 21)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q60 q61)
                                                  have q102 := Tropic.spot_intro q6 q13 18 (x - R.val (res G x)) 61 rfl rfl
                                                  have q108 := Tropic.spot_intro q6 q13 19 (a - R.val (res G a)) 61 rfl rfl
                                                  have q113 := Tropic.spot_intro q6 q13 0 (b - R.val (res G b)) 61 rfl rfl
                                                  have q120 := fun (q1 : ¬res G x = q3) => have q41 := (fun (q39 : R.val (res G x) = q40) => q1 (@Iff.mpr _ _ (@RTrop.eq G _ q3) q39) :); have q42 := (Tropic.Op.impApp _ _ (@R.gap G
                                                    (res G x) q3) (Iff.mpr (@Iff.refl _) q41) :); have q44 := (fun (q38 : ¬Tropic.Cmp q6 (v G) (Tropic.Step.one q6) q8) => @Iff.mp _ (¬¬Grow (v G) 1 (R.val (res G x) - q40)) (@Iff.refl _) q42
                                                    (@Iff.mpr _ _ (@Iff.refl _) q38) :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ q34 _ _ (Tropic.spot_intro q6 q13 2 q8 61 rfl rfl) (Classical.byContradiction q44)
                                                    (@Tropic.Step.cmp_z q6 _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@line_mass_approx G a b ma mb))) (Tropic.Mag.rootMark q6 (v G)) :); have q48 := (fun (q46 : Tropic.Good q6 false false q8) => q1
                                                    (@Iff.mpr _ _ (@RTrop.eq G _ q3) (@Iff.mpr _ _ (@Tropic.Op.eqSub q6 _ _) q46)) :); have q51 := (fun (q33 : Tropic.Cmp q6 q7 q8 q11) => have q49 := (Tropic.Mag.weak _ _ _ _ _ _
                                                    (Tropic.spot_intro q6 q13 2 q8 61 rfl rfl) _ _ (Tropic.spot_intro q6 q13 17 q11 61 rfl rfl) q33 q48 (Tropic.Mag.twoMark q6 (v G)) :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                    (Tropic.spot_intro q6 q13 17 q11 61 rfl rfl) _ _ q34 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@mesh_spec G))) q37 _ (Tropic.Mag.plus _ _ _ _ q45 _ q49)
                                                    (@Tropic.checked q6 q13 _ 61 rfl rfl) :); (Tropic.Mag.finish _ _ q50 :) :); have q52 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q13 17 q11 61 rfl rfl) q51 :);
                                                    have q53 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 61 17)) q52 2 :); have q78 := (fun (q54 : Tropic.Cmp q6 q7 q8 q10) => have q55 := (Tropic.Mag.weak _ _ _ _ _ _
                                                    (Tropic.spot_intro q6 q13 2 q8 61 rfl rfl) _ _ (Tropic.spot_intro q6 q13 14 q10 61 rfl rfl) q54 q48 (Tropic.Mag.rootMark q6 q7) :); have q73 := (fun (q71 : Tropic.Good q6 true true q10) =>
                                                    have q72 := (Tropic.Step.sign_zero _ q10 (@Tropic.Op.maxX q6 q9 _) q71 :); (Tropic.Step.cmp_link _ _ _ _ q54 q48 q72 :) :); have q75 := (fun (q56 : ¬Tropic.Cmp q6 q7 q10 q11) =>
                                                    have q63 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q13 17 q11 61 rfl rfl) q56 :); have q64 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 61 17))) q63 2 :); have q70 := (Tropic.Lin.plus _ _ _ _ _ q62 _ (Tropic.Lin.plus _ _ _ _ _ q64 _ q69) :); (Tropic.Lin.finish q6 q13 true q10 true (Tropic.Pack.spot
                                                    (Nat.pow 61 14)) (Tropic.spot_intro q6 q13 14 q10 61 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 61 20)) (Tropic.Pack.spot (Nat.pow 61 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 21)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 61 14)) (Tropic.Pack.spot (Nat.pow 61 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 15)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 61 22)) (Tropic.Pack.spot (Nat.pow 61 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 15))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 61 16)) (Tropic.Pack.spot (Nat.pow 61 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 15)))) 2))) (Tropic.Pack.spot (Nat.pow 61 21))) (Tropic.Pack.plus
                                                    (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 17))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 22)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 61 16))) 2)))) q70 0 (@Tropic.checked q6 q13 _ 61 rfl rfl) q73 :) :); have q76 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 14 q10 61 rfl rfl) _ _
                                                    (Tropic.spot_intro q6 q13 17 q11 61 rfl rfl) (Classical.byContradiction q75) (Tropic.Step.cmp_link _ _ _ _ q54 q48) (Tropic.Mag.rootMark q6 q7) :);
                                                    have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 17 q11 61 rfl rfl) _ _ (Tropic.spot_intro q6 q13 2 q8 61 rfl rfl) q51 q37 _ (Tropic.Mag.plus _ _ _ _ q55 _ q76)
                                                    (@Tropic.checked q6 q13 _ 61 rfl rfl) :); (Tropic.Mag.finish _ _ q77 :) :); have q79 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q13 14 q10 61 rfl rfl) q78 :);
                                                    have q80 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 14))) q79 2 :); have q81 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q8 _ q32) _
                                                    (Tropic.Lin.plus _ _ _ _ _ q53 _ q80) :); have q99 := (fun (q82 : Tropic.Cmp q6 q7 q8 q12) => have q83 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 2 q8 61 rfl rfl) _ _
                                                    (Tropic.spot_intro q6 q13 16 q12 61 rfl rfl) q82 q48 (Tropic.Mag.rootMark q6 q7) :); have q94 := (fun (q92 : Tropic.Good q6 true false q12) => Tropic.Step.cmp_link _ _ _ _ q82 q48
                                                    (Tropic.Step.sign_zero _ _ q92 q65) :); have q96 := (fun (q84 : ¬Tropic.Cmp q6 q7 q12 q11) => have q85 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                    (Tropic.spot_intro q6 q13 17 q11 61 rfl rfl) q84 :); have q86 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 17))) q85 2 :);
                                                    have q91 := (Tropic.Lin.plus _ _ _ _ _ q90 _ (Tropic.Lin.plus _ _ _ _ _ q86 _ q89) :); (Tropic.Lin.finish q6 q13 true q12 false (Tropic.Pack.spot (Nat.pow 61 16))
                                                    (Tropic.spot_intro q6 q13 16 q12 61 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 20))
                                                    (Tropic.Pack.spot (Nat.pow 61 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 21)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 14))
                                                    (Tropic.Pack.spot (Nat.pow 61 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 15)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 61 22)) (Tropic.Pack.spot (Nat.pow 61 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 15))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 61 16)) (Tropic.Pack.spot (Nat.pow 61 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 15)))) 2))) (Tropic.Pack.spot (Nat.pow 61 21))) (Tropic.Pack.plus (Tropic.Pack.times
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 17))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 14)) (Tropic.Pack.spot (Nat.pow 61 22))))) q91 1
                                                    (@Tropic.checked q6 q13 _ 61 rfl rfl) q94 :) :); have q97 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 16 q12 61 rfl rfl) _ _ (Tropic.spot_intro q6 q13 17 q11 61 rfl rfl)
                                                    (Classical.byContradiction q96) (Tropic.Step.cmp_link _ _ _ _ q82 q48) (Tropic.Mag.rootMark q6 q7) :); have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                    (Tropic.spot_intro q6 q13 17 q11 61 rfl rfl) _ _ (Tropic.spot_intro q6 q13 2 q8 61 rfl rfl) q51 q37 _ (Tropic.Mag.plus _ _ _ _ q83 _ q97) (@Tropic.checked q6 q13 _ 61 rfl rfl) :);
                                                    (Tropic.Mag.finish _ _ q98 :) :); have q100 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q13 16 q12 61 rfl rfl) q99 :); have q101 := (Tropic.Lin.times _ _ _ _
                                                    (Tropic.Pack.spot (Nat.pow 61 16)) q100 2 :); have q105 := (fun (q103 : Tropic.Cmp q6 q7 q8 (x - R.val (res G x))) => have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _ q102 _ _ q34
                                                    (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@res_approx G x) hx)) (Tropic.Step.cmp_link _ _ _ _ q103 q48) _ (@Tropic.Mag.plus q6 q13 _ _ q45 _ (@Tropic.Mag.weak q6 q13 _ q7 q8 _
                                                    (Tropic.spot_intro q6 q13 2 q8 61 rfl rfl) _ _ q102 q103 q48 (Tropic.Mag.twoMark q6 (v G)))) (@Tropic.checked q6 q13 _ 61 rfl rfl) :); (Tropic.Mag.finish _ _ q104 :) :);
                                                    have q106 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q102 q105 :); have q107 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 18))) q106 2 :);
                                                    have q111 := (fun (q109 : Tropic.Cmp q6 q7 q8 (a - R.val (res G a))) => have q110 := (Tropic.Mag.forceOut _ _ _ _ _ _ q108 _ _ q34 (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _
                                                    (@res_approx G a) ma)) (Tropic.Step.cmp_link _ _ _ _ q109 q48) _ (@Tropic.Mag.plus q6 q13 _ _ q45 _ (@Tropic.Mag.weak q6 q13 _ q7 q8 _
                                                    (Tropic.spot_intro q6 q13 2 q8 61 rfl rfl) _ _ q108 q109 q48 (Tropic.Mag.twoMark q6 (v G)))) (@Tropic.checked q6 q13 _ 61 rfl rfl) :); (Tropic.Mag.finish _ _ q110 :) :);
                                                    have q112 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q108 q111 :); have q117 := (fun (q4 : ¬Tropic.Cmp q6 q7 q8 (b - R.val (res G b))) => have q114 := (Tropic.Lin.plus _ _ _ _
                                                    (Tropic.Pack.spot (Nat.pow 61 19)) q112 (Tropic.Pack.spot (Nat.pow 61 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q113 q4) :); have q115 := (Tropic.Lin.plus _ _ _ _ _
                                                    (Tropic.Lin.plus _ _ _ _ _ q101 _ q107) _ q114 :); (Tropic.Lin.finish q6 q13 false q8 false (Tropic.Pack.spot (Nat.pow 61 2)) (@Tropic.spot_intro q6 _ 2 q8 61 rfl rfl) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 3)) (Tropic.Pack.spot (Nat.pow 61 4)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 61 6)) 2) (Tropic.Pack.swap (Tropic.Pack.times
                                                    (Tropic.Pack.spot (Nat.pow 61 5)) 1))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 2)) (Tropic.Pack.spot (Nat.pow 61 6)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 7)))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 8)) (Tropic.Pack.spot
                                                    (Nat.pow 61 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 10))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 61 11)) 2) (Tropic.Pack.swap (Tropic.Pack.times
                                                    (Tropic.Pack.spot (Nat.pow 61 10)) 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 12))
                                                    (Tropic.Pack.spot (Nat.pow 61 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 13))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 61 14)) (Tropic.Pack.spot (Nat.pow 61 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 15)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 61 16)) (Tropic.Pack.spot (Nat.pow 61 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 15))))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 18)) (Tropic.Pack.spot (Nat.pow 61 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 13)))) 2) (Tropic.Pack.plus (Tropic.Pack.swap
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 19)) (Tropic.Pack.spot (Nat.pow 61 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 8))))) (Tropic.Pack.swap
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 0)) (Tropic.Pack.spot (Nat.pow 61 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 9))))))))) (Tropic.Pack.plus
                                                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 61 17)) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 14))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 61 16)) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 18))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 19))
                                                    (Tropic.Pack.spot (Nat.pow 61 0))))) (Tropic.Lin.plus _ _ _ _ _ q81 _ q115) 1 (@Tropic.checked q6 q13 _ 61 rfl rfl) q48 :) :); have q118 := (Tropic.Step.cmp_link _ _ _ _
                                                    (Classical.byContradiction q117) q48 :); have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 61 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 61 rfl rfl) (@Iff.mp _ _
                                                    (@Iff.refl _) (@Tropic.Op.impApp _ _ (@res_approx G b) mb)) q118 _ (@Tropic.Mag.plus q6 q13 _ _ q45 _ (@Tropic.Mag.weak q6 q13 _ q7 q8 _ (Tropic.spot_intro q6 q13 2 q8 61 rfl rfl) _ _ q113
                                                    (Classical.byContradiction q117) q48 (Tropic.Mag.twoMark q6 (v G)))) (@Tropic.checked q6 q13 _ 61 rfl rfl) :); (Tropic.Mag.finish _ _ q119 :)
                                                  exact Classical.byContradiction q120)
  rw [k,res_mul (G.mod_mass _) hx,res_line_mass,e]

end Scale
end OAI.NumberTheory.RankCircuits.NSA
