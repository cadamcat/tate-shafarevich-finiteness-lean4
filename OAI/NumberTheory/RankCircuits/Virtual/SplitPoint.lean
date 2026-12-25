-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.Virtual.Round
public import OAI.NumberTheory.RankCircuits.Momentum.Tails

/-!
# Building blocks for steep split recipes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip MeasureTheory Momentum

variable {F : Frame S}

def gapMass (c m : Pair F.M) : ℝ := ‖m.site-c.site‖/(c.score-1-m.score)

/-- Data for crafting one level of a split. Effective increment
bound is lift d times gapMass, with arbitrarily small loss. -/
structure Craft (F : Frame S) (c m : Pair F.M) (t v : Finset (Pair F.M)) : Prop where
  low : m.score < c.score - 1
  center : c ∈ t
  subset : t ⊆ v
  new {p} (hp : p ∈ v) (hn : p ∉ t) (k) :
    min (p.profile k) (m.profile k) ≤ c.profile k
  sites (A : Book F.M) (s : Split F.M)
    (h : A.sites = spots t) (g : s.B.sites = spots v) (l : s.lo = m) :
    SplitSites F A s

namespace Craft

variable {c m : Pair F.M} {t v : Finset (Pair F.M)}
  (C : Craft F c m t v)
  {d ε : ℝ} {A B : Book F.M}

include C

lemma gapMass_nonneg : 0 ≤ gapMass c m := by
  unfold gapMass; exact div_nonneg (norm_nonneg _) (sub_nonneg.mpr C.low.le)

lemma diff_bound (hd : 0 ≤ d) (he : 0 < ε)
    (hA : Round t (-ε) 0 A) (hB : Round v d (d+ε) B) (k) :
    min (B.profile k) (m.profile k) - A.profile k ≤ d+2*ε := by
  obtain ⟨p,hp,E⟩ := hB.above k
  by_cases hn : p ∈ t
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := min (Book.profile B k) (Pair.profile m k)
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q5 := @Cash.Rules.min_rule ℝ q4 (Book.profile B k) (Pair.profile m k)
     let q6 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q7 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q7
     let q9 := Cash.Proof.pre (Book.profile B k) 1 Cash.Proof.eps
     have q10 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
     have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Book.profile B k)) q8 q10
     have q12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 (And.left q5)
     have q13 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Pair.profile p k)) (@Cash.Proof.normAdd ℝ _ d ε _ _ _ (@Cash.Proof.normAtom ℝ _ d) (@Cash.Proof.normAtom ℝ _ ε) (@Cash.Proof.ajs ℝ _ _ _))
       (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q14 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Book.profile B k)) q14
     let q16 := Cash.Proof.pre ε 1 Cash.Proof.eps
     let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
     let q18 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
     let q19 := Cash.Proof.pre d 1 Cash.Proof.eps
     let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Pair.profile p k) 1 Cash.Proof.eps)
     have q21 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q18 q17) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) q20)
     have q22 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q17 q18) q21
     have q23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q13 q15 q22) E
     have q24 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q16) rfl
     have q25 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 ε) q24
     have q26 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) (Cash.Proof.leaf ⟨2, 0, 0⟩ q16)
     have q27 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 d) q25 q26
     have q28 := @Cash.Proof.cLeaf ℝ q4 q16 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q29 := @Cash.Proof.cLeaf ℝ q4 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q30 := Cash.Proof.both _ _ _ _ _ _ _ q28 q29 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     let q31 := Cash.Proof.pre (Book.profile A k) 1 Cash.Proof.eps
     have q32 := @Cash.Proof.cLeaf ℝ q4 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Book.profile A k)) q32
     let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
     let q35 := Cash.Proof.leaf ⟨0, 1, 0⟩ q31
     have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q33 (@Cash.Proof.aj ℝ q4 q34 q35)
     let q37 := Cash.Proof.leaf ⟨0, 2, 0⟩ q16
     have q38 := @Cash.Proof.ajs ℝ q4 q35 (Cash.Proof.leaf ⟨0, 1, 0⟩ q19)
     have q39 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q34 q37) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q19) q35)
     have q40 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q34 q37) q38 q39
     have q41 := Cash.Proof.normSub _ _ _ _ _ q36 (Cash.Proof.normNeg _ _ _ q27 q30) q40
     have q43 := @Cash.Proof.aLeaf ℝ q4 q16 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
     let q44 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
     let q45 := Cash.Proof.node q18 q44
     have q46 := @Cash.Proof.left1 ℝ _ q18 q17 q37 q44 q45 q43 (@Cash.Proof.aj ℝ q4 q18 q44)
     have q47 := Cash.Proof.right1 _ _ _ _ _ q46 (@Cash.Proof.aj ℝ q4 q34 q45)
     let q48 := Cash.Proof.node q35 q20
     have q49 := Cash.Proof.both _ _ _ _ _ _ _ q29 (@Cash.Proof.ajs ℝ q4 q20 q35) (@Cash.Proof.azl ℝ q4 q48)
     have q50 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q34 q45) q48
     have q52 := @Cash.Proof.cLeaf ℝ q4 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q53 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 ε) q52
     have q54 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Pair.profile p k)) q53 (@Cash.Proof.ajs ℝ q4 q20 q44)
     have q55 := @Cash.Proof.cLeaf ℝ q4 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q56 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Pair.profile p k) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q57 := Cash.Proof.both _ _ _ _ _ _ _ q55 q56 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q58 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Book.profile A k)) (Cash.Proof.normNeg _ _ _ q54 q57) (@Cash.Proof.right1 ℝ _ q17 _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ q17 _))
     have q59 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q58 (Round.below hA hn k)
     have q60 := @Cash.Proof.left1 ℝ _ q18 q44 q17 Cash.Proof.z q18 q55 (@Cash.Proof.azr ℝ q4 q18)
     let q61 := Cash.Proof.node q34 q18
     have q62 := @Cash.Proof.left1 ℝ _ q34 q45 q17 q18 q61 q60 (@Cash.Proof.aj ℝ q4 q34 q18)
     have q63 := @Cash.Proof.cLeaf ℝ q4 q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q64 := Cash.Proof.both _ _ _ _ _ _ _ q63 q56 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q65 := Cash.Proof.both _ _ _ _ _ _ _ q62 q64 (@Cash.Proof.azr ℝ q4 q61)
     have q68 := fun (q1 : ¬q2 - Book.profile A k ≤ d + 2 * ε) => have q42 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q41 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q51 := (Cash.Proof.hadd _ _ _ _ _ q23 q42
       (Cash.Proof.both _ _ _ _ _ _ _ q47 q49 q50) :); have q66 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q51 q59 q65 :); have q67 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q12 q66 (@Cash.Proof.both ℝ _ _ _ q34 q18 _ _ _
       (@Cash.Proof.cLeaf ℝ _ q6 _ _ rfl) q14 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q67 :)
     exact Classical.byContradiction q68)
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := Pair.profile m k
     let q3 := min (Book.profile B k) q2
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q7 := Pair.profile p k
     let q8 := Cash.Proof.pre (min q7 q2) 1 Cash.Proof.eps
     have q9 := @Cash.Proof.cLeaf ℝ q6 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (min q7 q2)) q9
     let q11 := Cash.Proof.pre q7 1 Cash.Proof.eps
     let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
     let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
     have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q7) q10 (@Cash.Proof.ajs ℝ q6 q12 q13)
     have q16 := fun (q5 : min q7 q2 = q7) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q14 q5
     have q19 := fun (q17 : min q7 q2 = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ q13 _ (@Cash.Proof.normAtom ℝ _ q2) q10 (@Cash.Proof.ajs ℝ _ _ q13)) q17
     have q20 := And.right (And.right (@Cash.Rules.min_rule ℝ q6 q7 q2))
     have q22 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q8) (@Eq.refl Bool true)
     have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q11) rfl
     let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
     have q25 := @Cash.Proof.aj ℝ q6 q24 (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
     let q27 := Cash.Proof.pre ε 1 Cash.Proof.eps
     have q28 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q27) rfl
     have q29 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) (@Cash.Proof.normAtom ℝ q6 ε) q28
     let q30 := Cash.Proof.pre d 1 Cash.Proof.eps
     let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
     let q32 := Cash.Proof.leaf ⟨2, 0, 0⟩ q27
     have q33 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 d) q29 (@Cash.Proof.ajs ℝ q6 q31 q32)
     have q34 := @Cash.Proof.cLeaf ℝ q6 q27 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q35 := @Cash.Proof.cLeaf ℝ q6 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q36 := Cash.Proof.both _ _ _ _ _ _ _ q34 q35 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     let q37 := Cash.Proof.pre (Book.profile A k) 1 Cash.Proof.eps
     have q38 := @Cash.Proof.cLeaf ℝ q6 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (Book.profile A k)) q38
     let q40 := Cash.Proof.pre q3 1 Cash.Proof.eps
     let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
     let q42 := Cash.Proof.leaf ⟨0, 1, 0⟩ q37
     have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q39 (@Cash.Proof.aj ℝ q6 q41 q42)
     let q44 := Cash.Proof.leaf ⟨0, 2, 0⟩ q27
     let q45 := Cash.Proof.leaf ⟨0, 1, 0⟩ q30
     let q46 := Cash.Proof.node q45 q42
     have q47 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q41 q44) q46
     have q48 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q41 q44) (@Cash.Proof.ajs ℝ q6 q42 q45) q47
     have q49 := Cash.Proof.normSub _ _ _ _ _ q43 (Cash.Proof.normNeg _ _ _ q33 q36) q48
     have q52 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q7) (@Cash.Proof.normAdd ℝ _ d ε q31 _ _ (@Cash.Proof.normAtom ℝ q6 d) (@Cash.Proof.normAtom ℝ q6 ε) (@Cash.Proof.ajs ℝ _ q31 _)) (@Cash.Proof.right1 ℝ _ _ q31 q12 _ _
       (@Cash.Proof.aj ℝ _ q12 q31) (@Cash.Proof.aj ℝ _ _ _))
     let q53 := Cash.Proof.pre (Book.profile B k) 1 Cash.Proof.eps
     have q54 := @Cash.Proof.cLeaf ℝ q6 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q55 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (Book.profile B k)) q54
     have q56 := @Cash.Proof.ajs ℝ q6 q31 (Cash.Proof.leaf ⟨0, 1, 0⟩ q53)
     let q57 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q53) q31
     have q58 := Cash.Proof.left1 _ _ _ _ _ q56 (@Cash.Proof.aj ℝ q6 q12 q57)
     let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
     have q60 := @Cash.Proof.aj ℝ q6 q59 (Cash.Proof.node q12 q57)
     have q61 := Cash.Proof.normSub _ _ _ _ _ q52 q55 (Cash.Proof.left1 _ _ _ _ _ q58 q60)
     have q62 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q61 E
     have q63 := And.left (@Cash.Rules.min_rule ℝ q6 (Book.profile B k) q2)
     have q64 := @Cash.Proof.cLeaf ℝ q6 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q65 := Cash.Proof.leaf ⟨0, 1, 0⟩ q40
     have q66 := @Cash.Proof.normNeg ℝ _ q3 q41 q65 (@Cash.Proof.normAtom ℝ q6 q3) q64
     have q67 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q53) q65
     have q68 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Book.profile B k)) q66 q67
     have q69 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q68 q63
     have q70 := @Cash.Proof.cLeaf ℝ q6 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q71 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 ε) q70
     have q72 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Pair.profile c k)) q71 (@Cash.Proof.ajs ℝ _ _ _)
     have q73 := @Cash.Proof.cLeaf ℝ q6 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q74 := Cash.Proof.pre (Pair.profile c k) 1 Cash.Proof.eps
     have q75 := @Cash.Proof.cLeaf ℝ q6 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q76 := Cash.Proof.both _ _ _ _ _ _ _ q73 q75 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q77 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Book.profile A k)) (Cash.Proof.normNeg _ _ _ q72 q76) (@Cash.Proof.right1 ℝ _ q59 _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ q59 _))
     have q78 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q77 (Round.below hA (center C) k)
     have q79 := Cash.Proof.hadd _ _ _ _ _ q69 q78 (@Cash.Proof.both ℝ _ q65 _ q59 _ _ _ _ (@Cash.Proof.aj ℝ _ q65 q59) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q80 := @Cash.Proof.aLeaf ℝ q6 q27 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     let q81 := Cash.Proof.node q65 q32
     have q82 := @Cash.Proof.right1 ℝ _ q65 q59 q59 q32 q81 q80 (@Cash.Proof.aj ℝ q6 q65 q32)
     have q83 := @Cash.Proof.cLeaf ℝ q6 q53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q84 := Cash.Proof.leaf ⟨0, 1, 0⟩ q74
     let q85 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q37) q84
     let q86 := Cash.Proof.node q31 q85
     have q87 := Cash.Proof.both _ _ _ _ _ _ _ q83 (@Cash.Proof.aj ℝ q6 q31 q85) (@Cash.Proof.azl ℝ q6 q86)
     have q88 := Cash.Proof.left1 _ _ _ _ _ q87 (@Cash.Proof.aj ℝ q6 q12 q86)
     have q89 := @Cash.Proof.aj ℝ q6 q81 (Cash.Proof.node q12 q86)
     have q90 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q62 q79 (Cash.Proof.both _ _ _ _ _ _ _ q82 q88 q89)
     have q91 := @Cash.Proof.cLeaf ℝ q6 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q92 := @Cash.Proof.cLeaf ℝ q6 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q93 := @Cash.Proof.cLeaf ℝ q6 q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q94 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q37) q84 q42 Cash.Proof.z q84 q93 (@Cash.Proof.azl ℝ q6 q84)
     have q95 := Cash.Proof.both _ _ _ _ _ _ _ q92 q94 (@Cash.Proof.azl ℝ q6 q84)
     have q96 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q11) q46 q12 q86 Cash.Proof.z q84 q84 q91 q95 (@Cash.Proof.azl ℝ q6 q84)
     have q97 := @Cash.Proof.cLeaf ℝ q6 q27 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q98 := @Cash.Proof.left1 ℝ _ q24 q44 q32 Cash.Proof.z q24 q97 (@Cash.Proof.azr ℝ q6 q24)
     let q99 := Cash.Proof.node q24 q44
     have q100 := @Cash.Proof.both ℝ _ q41 q99 q65 q32 Cash.Proof.z q24 q24 q64 q98 (@Cash.Proof.azl ℝ q6 q24)
     have q101 := Cash.Proof.both _ _ _ _ _ _ _ q100 q96 (@Cash.Proof.aj ℝ q6 q24 q84)
     have q103 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q13 _ (@Cash.Proof.normAtom ℝ q6 (Pair.profile c k)) q10 (@Cash.Proof.ajs ℝ _ _ q13)) (new C hp hn k)
     have q104 := @Cash.Proof.cLeaf ℝ q6 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q105 := @Cash.Proof.both ℝ _ q13 (Cash.Proof.leaf ⟨1, 0, 0⟩ q74) q24 q84 Cash.Proof.z Cash.Proof.z Cash.Proof.z q104 q75 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     let q109 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q110 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q111 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 d) q110 (@Cash.Proof.azr ℝ q6 q31)
     have q112 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q111 hd
     have q113 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q109) rfl
     have q114 := Cash.Proof.mulL _ _ _ _ _ _ q22 q113 (@Cash.Proof.aj ℝ _ q24 _)
     have q116 := @Cash.Proof.right0 ℝ _ q45 q42 q31 Cash.Proof.z q42 q35 (@Cash.Proof.azl ℝ q6 q42)
     have q117 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q109) q42
     have q118 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q41 q99) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q109) q42)
     have q119 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q116 q117) q118
     have q121 := And.right (@Cash.Rules.min_rule ℝ q6 (Book.profile B k) q2)
     have q122 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 q3 _ q65 _ (@Cash.Proof.normAtom ℝ _ q2) q66 (@Cash.Proof.ajs ℝ _ _ q65)) (And.left q121)
     have q123 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 ε) q110 (@Cash.Proof.azr ℝ q6 q59)
     have q124 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q123 he
     have q125 := Cash.Proof.hadd _ _ _ _ _ q78 q124 (@Cash.Proof.left0 ℝ _ q59 q85 q59 q32 _ q80 (@Cash.Proof.aj ℝ _ q32 q85))
     have q126 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q122 q125 (@Cash.Proof.both ℝ _ q65 _ q32 q85 q81 _ _ (@Cash.Proof.aj ℝ q6 q65 q32) (@Cash.Proof.aj ℝ _ _ q85) (@Cash.Proof.aj ℝ _ q81 _))
     have q130 := fun (q1 : ¬q3 - Book.profile A k ≤ d + 2 * ε) => have q50 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q49 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q107 := (fun (q21 : Cash.Proof.Holds Cash.Proof.Kind.eq
       (Cash.Proof.node q13 q12)) => have q26 := (Cash.Proof.heqMul _ _ _ q21 (Cash.Proof.mulL _ _ _ _ _ _ q22 q23 q25) :); have q51 := (Cash.Proof.hadd _ _ _ _ _ q26 q50 (@Cash.Proof.both ℝ _ q24 _ _ q46 _ _ _
       (@Cash.Proof.right1 ℝ _ q41 q44 q24 _ _ (@Cash.Proof.aj ℝ _ q24 q44) (@Cash.Proof.aj ℝ _ q41 _)) (@Cash.Proof.aj ℝ _ _ q46) (@Cash.Proof.aj ℝ _ _ _)) :);
       have q102 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q51 q90 q101 :); have q106 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q103 q102 q105 :); (Cash.Proof.hfalse q106 :) :); have q129 := (fun
       (q108 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q13 (Cash.Proof.leaf ⟨1, 0, 0⟩ q109))) => have q115 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q108 q114) q50 (@Cash.Proof.both ℝ _ q24 _ _ q46 _ _ _
       (@Cash.Proof.right1 ℝ _ q41 q44 q24 q99 _ (@Cash.Proof.aj ℝ _ q24 q44) (@Cash.Proof.aj ℝ _ q41 q99)) (@Cash.Proof.aj ℝ _ _ q46) (@Cash.Proof.aj ℝ _ _ _)) :); have q120 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q112 q115 q119 :);
       have q127 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q120 q126 (@Cash.Proof.both ℝ _ _ _ q81 _ q24 q84 _ q100 (@Cash.Proof.both ℝ _ _ q42 _ q85 _ q84 q84 (@Cash.Proof.cLeaf ℝ _ q109 _ _ (@Eq.refl Bool true)) q94
       (@Cash.Proof.azl ℝ q6 q84)) (@Cash.Proof.aj ℝ q6 q24 q84)) :); have q128 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q103 q127 q105 :); (Cash.Proof.hfalse q128 :) :); (Or.elim (Or.imp q16 q19 q20) q107 q129 :)
     exact Classical.byContradiction q130)

lemma price_bound (hd : 0 ≤ d) (he : 0 < ε) (he1 : ε ≤ 1)
    (hA : Round t (-ε) 0 A) (hB : Round v d (d+ε) B) :
    ∫ k, max 0 (min (B.profile k) (m.profile k) - A.profile k) ∂Λ F.M ≤
      (d+2*ε)*gapMass c m := by
  let U := {k | c.score-1-m.score < ⟪m.site-c.site,k⟫}
  have meas : MeasurableSet U := measurableSet_halfspace _ _
  have mass : Λ F.M U = ENNReal.ofReal (gapMass c m) :=
    Λ_halfspace _ (sub_pos.mpr C.low)
  have real : (Λ F.M).real U = gapMass c m := by
    rw [Measure.real,mass,ENNReal.toReal_ofReal C.gapMass_nonneg]
  calc
    _ ≤ ∫ k, U.indicator (fun _ => d+2*ε) k ∂Λ F.M := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => le_max_left ..)
        ((integrable_indicator_iff meas).mpr (integrableOn_const (by simp [mass])))
        (Eventually.of_forall fun k => ?_)
      by_cases hk : k ∈ U
      · rw [indicator_of_mem hk]
        exact max_le (by positivity) (C.diff_bound hd he hA hB k)
      · rw [indicator_of_notMem hk]
        have g := hA.below C.center k
        simp only [Pair.profile] at g ⊢
        simp only [U, mem_ofPred_eq, inner_sub_left, not_lt] at hk
        (set_option backward.isDefEq.respectTransparency false in
         let q2 := min (Book.profile B k) (m.score + ⟪m.site, k⟫)
         let q3 := q2 - Book.profile A k
         let q4 := max 0 q3
         let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
         let q6 := Cash.Proof.pre ε 1 Cash.Proof.eps
         have q7 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 ε) q7
         let q9 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
         have q10 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q9
         have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q8 q10
         have q12 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.ge _ _ _ q11 he1
         have q13 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 c.score) (@Cash.Proof.normAtom ℝ q5 (⟪c.site, k⟫)) (@Cash.Proof.ajs ℝ _ _ _)
         let q14 := Cash.Proof.pre ⟪c.site, k⟫ 1 Cash.Proof.eps
         let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
         let q16 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c.score 1 Cash.Proof.eps)
         have q17 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q15 q9) (@Cash.Proof.aj ℝ q5 (Cash.Proof.node q15 q9) q16)
         have q18 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre c.score 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q19 := @Cash.Proof.cLeaf ℝ q5 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q20 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q21 := Cash.Proof.both _ _ _ _ _ _ _ q19 q20 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
         have q22 := Cash.Proof.both _ _ _ _ _ _ _ q21 q18 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
         have q23 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q13 q8 q17) q22
         have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Book.profile A k)) q23 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
         have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 g
         let q27 := max 0 q3
         let q28 := Cash.Proof.pre q4 1 Cash.Proof.eps
         have q29 := @Cash.Proof.cLeaf ℝ q5 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) q29
         let q31 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
         have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q30 (@Cash.Proof.azl ℝ q5 q31)
         have q34 := fun (q26 : q27 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q32 q26
         have q36 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Book.profile A k) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (Book.profile A k)) q36
         let q38 := Cash.Proof.pre q2 1 Cash.Proof.eps
         let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
         let q40 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Book.profile A k) 1 Cash.Proof.eps)
         have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q37 (@Cash.Proof.aj ℝ q5 q39 q40)
         let q42 := Cash.Proof.node q40 q31
         have q43 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q40 q31) (@Cash.Proof.aj ℝ q5 q39 q42)
         have q45 := fun (q35 : q27 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q41 q30 q43) q35
         have q46 := And.right (And.right (@Cash.Rules.max_rule ℝ q5 0 q3))
         have q48 := @Cash.Proof.cLeaf ℝ q5 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q52 := @Cash.Rules.min_rule ℝ q5 (Book.profile B k) (m.score + ⟪m.site, k⟫)
         have q53 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 m.score) (@Cash.Proof.normAtom ℝ q5 (⟪m.site, k⟫)) (@Cash.Proof.ajs ℝ _ _ _)
         have q54 := @Cash.Proof.cLeaf ℝ q5 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         let q55 := Cash.Proof.leaf ⟨0, 1, 0⟩ q38
         have q56 := @Cash.Proof.normNeg ℝ _ q2 q39 q55 (@Cash.Proof.normAtom ℝ q5 q2) q54
         let q57 := Cash.Proof.pre m.score 1 Cash.Proof.eps
         let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
         let q59 := Cash.Proof.pre ⟪m.site, k⟫ 1 Cash.Proof.eps
         let q60 := Cash.Proof.leaf ⟨1, 0, 0⟩ q59
         have q61 := @Cash.Proof.aj ℝ q5 q60 (Cash.Proof.node q55 q58)
         have q62 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q58 q55) q61
         have q63 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q53 q56 q62) (And.left (And.right q52))
         have q64 := @Cash.Proof.cLeaf ℝ q5 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q65 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 m.score) q64
         have q66 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q67 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q66
         have q68 := @Cash.Proof.ajs ℝ q5 q16 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
         have q69 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 c.score) q67 q68
         have q70 := @Cash.Proof.aj ℝ q5 q16 (Cash.Proof.leaf ⟨0, 1, 0⟩ q57)
         let q71 := Cash.Proof.node q16 (Cash.Proof.leaf ⟨0, 1, 0⟩ q57)
         have q72 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q71
         have q73 := Cash.Proof.normSub _ _ _ _ _ q69 q65 (Cash.Proof.left1 _ _ _ _ _ q70 q72)
         have q74 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (⟪m.site, k⟫)) (@Cash.Proof.normNeg ℝ _ _ q15 _ (@Cash.Proof.normAtom ℝ q5 (⟪c.site, k⟫)) q19) (@Cash.Proof.ajs ℝ _ q60 _)
         have q75 := @Cash.Proof.cLeaf ℝ q5 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q76 := @Cash.Proof.cLeaf ℝ q5 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q77 := Cash.Proof.both _ _ _ _ _ _ _ q75 q76 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
         have q78 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q15
         let q79 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q15
         let q80 := Cash.Proof.leaf ⟨0, 1, 0⟩ q59
         have q81 := Cash.Proof.right0 _ _ _ _ _ q78 (@Cash.Proof.aj ℝ q5 q79 q80)
         have q82 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q79 q80) q71
         have q83 := Cash.Proof.normSub _ _ _ _ _ q73 (Cash.Proof.normNeg _ _ _ q74 q77) (Cash.Proof.left0 _ _ _ _ _ q81 q82)
         have q84 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q83 hk
         have q85 := @Cash.Proof.right1 ℝ _ q79 q80 q60 Cash.Proof.z q79 q76 (@Cash.Proof.azr ℝ q5 q79)
         have q86 := Cash.Proof.right1 _ _ _ _ _ q64 (@Cash.Proof.azr ℝ q5 q16)
         let q87 := Cash.Proof.node q55 q16
         have q88 := @Cash.Proof.left1 ℝ _ q55 q58 q71 q16 q87 q86 (@Cash.Proof.aj ℝ q5 q55 q16)
         have q89 := Cash.Proof.both _ _ _ _ _ _ _ q85 q88 (@Cash.Proof.aj ℝ q5 q79 q87)
         have q91 := Cash.Proof.right0 _ _ _ _ _ q48 (@Cash.Proof.azl ℝ q5 q16)
         have q92 := Cash.Proof.left1 _ _ _ _ _ q91 (@Cash.Proof.aj ℝ q5 q40 q16)
         let q93 := Cash.Proof.node q40 q16
         have q94 := Cash.Proof.both _ _ _ _ _ _ _ q54 q92 (@Cash.Proof.azl ℝ q5 q93)
         have q95 := @Cash.Proof.right1 ℝ _ q79 (Cash.Proof.node q55 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q28) q16)) (Cash.Proof.node q39 q42) q93 (Cash.Proof.node q79 q93) q94 (@Cash.Proof.aj ℝ q5 q79 q93)
         have q97 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
         have q98 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ q15 _ _ _ q75 (@Cash.Proof.azr ℝ _ _)) q97
         have q99 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre c.score 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q100 := Cash.Proof.both _ _ _ _ _ _ _ q36 q99 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
         have q101 := @Cash.Proof.azr ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q6))
         have q103 := Cash.Proof.both _ _ _ _ _ _ _ q66 q20 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
         have q105 := fun (q1 : ¬q4 ≤ 0) => have q49 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q5)
           (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (Cash.Proof.negLE _ _ _ q1) :); have q51 := (fun (q47 : Cash.Proof.Holds Cash.Proof.Kind.eq q31) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q47 q49 q48) :);
           have q90 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q49 (Cash.Proof.hadd _ _ _ _ _ q63 q84 q89) (@Cash.Proof.right1 ℝ _ q79 q87 _ _ _ (@Cash.Proof.right1 ℝ _ q55 q16 _ _ _ (@Cash.Proof.aj ℝ _ _ q16)
           (@Cash.Proof.aj ℝ _ q55 _)) (@Cash.Proof.aj ℝ _ q79 _)) :); have q96 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Or.resolve_left (Or.imp q34 q45 q46) q51) q90 q95 :);
           have q102 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q25 q96 (Cash.Proof.both _ _ _ _ _ _ _ q98 q100 q101) :); have q104 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q12 q102 q103 :); (Cash.Proof.hfalse q104 :)
         exact Classical.byContradiction q105)
    _ = _ := by rw [integral_indicator meas,setIntegral_const,real,smul_eq_mul,mul_comm]

lemma make (hd : 0 ≤ d) {b} (hb : d*gapMass c m < b) :
    ∃ (A : Book F.M) (s : Split F.M),
      (SplitGood F A s ∧ splitBill F A s ≤ b) ∧
      (∀ p ∈ A.pairs, Under p t) ∧
      (∀ p ∈ v, Under (bump d p) s.B.pairs) ∧
      s.lo = m := by
  obtain ⟨ε,he,he1,budget⟩ : ∃ ε > (0 : ℝ), ε ≤ 1 ∧ (d+2*ε)*gapMass c m ≤ b := by
    have f : Continuous fun ε => (d+2*ε)*gapMass c m := by fun_prop
    have : ∀ᶠ ε in 𝓝[>] (0:ℝ), (d+2*ε)*gapMass c m < b :=
      (f.continuousWithinAt).eventually (gt_mem_nhds (by simpa using hb))

    obtain ⟨ε,hε,h⟩ := ((eventually_mem_set.mpr
      (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).and this).exists
    exact ⟨ε,hε.1,hε.2,h.le⟩
  obtain ⟨A,hA⟩ := round_book ⟨_,C.center⟩ (neg_neg_of_pos he)
  obtain ⟨B,hB⟩ := round_book ⟨_,C.subset C.center⟩ (lt_add_of_pos_right d he)
  have low : m.score < A.row.score := C.low.trans_le
    ((show c.score - 1 ≤ c.score + -ε by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                          have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre ε 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 ε) q3
                                          have q5 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
                                          have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q4 q5
                                          have q7 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q6 he1
                                          have q8 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q8
                                          have q10 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c.score 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                          have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 c.score) q9 q10
                                          have q12 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre ε 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre c.score 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q14 := Cash.Proof.both _ _ _ _ _ _ _ q12 q13 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                          have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 c.score) q4 (@Cash.Proof.ajs ℝ _ _ _)) q14
                                          have q16 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
                                          have q17 := Cash.Proof.both _ _ _ _ _ _ _ q16 q13 (@Cash.Proof.azr ℝ _ _)
                                          have q19 := Cash.Proof.both _ _ _ _ _ _ _ q8 q12 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                          have q21 := fun (q1 : ¬c.score - 1 ≤ c.score + -ε) => have q18 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q11 q15 q17) (Cash.Proof.negLE _ _ _ q1) :);
                                            (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q7 q18 q19) :)
                                          exact Classical.byContradiction q21)).trans (hA.low C.center).score_le)
  let s : Split F.M := ⟨B,m,C.low.trans_le
    ((show c.score-1 ≤ c.score by (set_option backward.isDefEq.respectTransparency false in
                                   let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                   have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre c.score 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 c.score) q3
                                   have q5 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                   have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
                                     (@Cash.Proof.ajs ℝ _ _ _)) q4 (Cash.Proof.left1 _ _ _ _ _ q3 q5)
                                   have q8 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q10 := fun (q1 : ¬c.score - 1 ≤ c.score) => have q7 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 (Cash.Proof.negLE _ _ _ q1) :); have q9 := (Cash.Proof.hadd _ _ _ _ _ q7 (@Cash.Proof.hpos ℝ q2
                                     (⟨1, 0, 0⟩) rfl) q8 :); (Cash.Proof.hfalse q9 :)
                                   exact Classical.byContradiction q10)).trans (hB.over hd (C.subset C.center)).score_le)⟩
  refine ⟨A,s,⟨?_,(C.price_bound hd he he1 hA hB).trans budget⟩,
    fun _ => hA.under,fun _ => hB.low,rfl⟩
  refine ⟨?_,low,C.sites A s hA.sites hB.sites rfl,_, C.diff_bound hd he hA hB⟩
  intro p hp
  obtain ⟨q,hq,f⟩ := hA.under hp
  exact (hB.over hd (C.subset hq)).weaken f

end Craft

def slack (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

lemma slack_pos (n) : 0 < slack n := by unfold slack; positivity

lemma slack_small {ε} (h : 0 < ε) : ∀ᶠ n in atTop, slack n ≤ ε :=
  tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds h)

variable {T V : Lines F} {d : ℕ → ℝ} {c m : Line F.M}

/-- Strengthened guarantees of this split. -/
structure Promise (V : Lines F) (d : ℕ → ℝ) (m : Line F.M) (R : Recipe F T) : Prop where
  lo : ∀ᶠ n in atTop, (m n).Fits (R.s n).lo
  row (p) (hp : p ∈ V) : ∀ᶠ n in atTop, Under (bump (d n) (p n)) (R.s n).B.pairs

lemma eventual_choice {X : Type*} {P : ℕ → X → Prop}
    (h : ∀ᶠ n in atTop, ∃ x, P n x) : ∃ a : ℕ → X, ∀ᶠ n in atTop, P n (a n) := by
  obtain ⟨_,x,-⟩ := h.exists
  exact ⟨fun n => if g : ∃ x, P n x then g.choose else x, h.mono fun _ hn => by
    beta_reduce; rw [dif_pos hn]; exact hn.choose_spec⟩

lemma promising
    (h : ∀ᶠ n in atTop, Craft F (c n) (m n) (level T n) (level V n) ∧
      0 ≤ d n ∧ d n * gapMass (c n) (m n) < slack n) :
    ∃ R : Recipe F T, Promise V d m R := by
  have ex := h.mono fun _ hn => hn.1.make hn.2.1 hn.2.2
  obtain ⟨A,hA⟩ := eventual_choice ex
  obtain ⟨s,hs⟩ := eventual_choice hA
  let R : Recipe F T := {
    A := A
    s := s
    good := hs.mono fun _ hn => ⟨hn.1.1,hn.2.1⟩
    bill := fun _ he => (hs.and (slack_small he)).mono fun _ hn =>
      hn.1.1.2.trans (by simpa using hn.2)
  }
  exact ⟨R, hs.mono (fun n hn => by
    change (m n).Fits (s n).lo
    rw [hn.2.2.2]; exact fits_refl _),
    fun _ hp => hs.mono fun _ hn => hn.2.2.1 _ (to_level hp _)⟩


/-- Choosing lo sufficiently low. -/
lemma gap_small (p : Pair F.M) (x : F.M) (d ε : ℝ) (he : 0 < ε) :
    ∃ a < p.score-1, d * gapMass p ⟨x,a⟩ < ε := by
  obtain ⟨b,hb⟩ := exists_gt (max 0 (d * ‖x-p.site‖/ε))
  refine ⟨p.score - 1 - b, by (set_option backward.isDefEq.respectTransparency false in
                               let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                               have q3 := @Cash.Rules.max_rule ℝ q2 0 (d * ‖x - p.site‖ / ε)
                               have q4 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                                 (@Cash.Proof.azr ℝ _ _)) (And.left q3)
                               have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q5
                               have q7 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q7
                               have q9 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.score 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                               have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 p.score) q8 q9
                               have q11 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
                               have q12 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                 (Cash.Proof.pre p.score 1 Cash.Proof.eps))
                               have q13 := Cash.Proof.normSub _ _ _ _ _ q10 q6 (Cash.Proof.left0 _ _ _ _ _ q11 q12)
                               have q14 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q15 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre p.score 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q16 := Cash.Proof.both _ _ _ _ _ _ _ q14 q15 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                               have q17 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
                               have q18 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
                               have q19 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q14 q17) q15 q18
                               have q20 := Cash.Proof.normSub _ _ _ _ _ q13 (Cash.Proof.normNeg _ _ _ q10 q16) q19
                               have q22 := @Cash.Proof.normAtom ℝ q2 (max 0 (d * ‖x - p.site‖ / ε))
                               have q23 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (max 0 (d * ‖x - p.site‖ / ε)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q24 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (max 0 (d * ‖x - p.site‖ / ε)) 1 Cash.Proof.eps))
                               have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) (Cash.Proof.normNeg _ _ _ q22 q23) q24
                               have q26 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 hb
                               have q29 := fun (q1 : ¬p.score - 1 - b < p.score - 1) => have q21 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q20 (Cash.Proof.negLT _ _ _ q1) :); have q27 := (Cash.Proof.hadd _ _ _ _ _ q21 q26
                                 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) :); have q28 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q4 q27 q23 :); (Cash.Proof.hfalse q28 :)
                               exact Classical.byContradiction q29),?_⟩
  change d * (‖x-p.site‖/(p.score-1-(p.score-1-b))) < ε
  rw [sub_sub_cancel,← mul_div_assoc]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := ‖x - p.site‖
   let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q4 := d * q2
   let q5 := max 0 (q4 / ε)
   let q6 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q7 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q5) q7
   have q9 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
   have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 b) q8 q9
   have q11 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.gt _ _ _ q10 hb
   have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q14 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b⁻¹ 1 Cash.Proof.eps))
   have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (b⁻¹)) q13 q14
   have q17 := fun (q12 : 0 < b⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q15 q12
   have q19 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 b) q19
   let q21 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)
   have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q20 (@Cash.Proof.azl ℝ q3 q21)
   have q24 := fun (q18 : b ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 q18
   have q25 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 b))
   have q27 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (And.left (@Cash.Rules.max_rule ℝ q3 0 (q4 / ε)))
   have q28 := Cash.Proof.hadd _ _ _ _ _ q27 q11 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q7 (@Cash.Proof.azl ℝ _ _))
   have q29 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q31 := fun (q26 : Cash.Proof.Holds Cash.Proof.Kind.ge q21) => have q30 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q26 q28 q29 :); (Cash.Proof.hfalse q30 :)
   have q32 := Or.resolve_right (Or.imp q17 q24 (And.left q25)) q31
   have q33 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre b⁻¹ 1 Cash.Proof.eps)
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL b _ _ _ 1 q33) rfl
   have q35 := @Cash.Proof.preR ℝ _ (b⁻¹) q6 Cash.Proof.eps q6 1 (@Cash.Proof.epsR ℝ q3 q6)
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q35 (@Eq.refl Bool true)
   let q37 := Cash.Proof.pre b⁻¹ 1 q6
   let q38 := Cash.Proof.pre b 1 (Cash.Proof.pre b⁻¹ 1 Cash.Proof.eps)
   have q39 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q37) (Cash.Proof.leaf ⟨1, 0, 0⟩ q38)
   have q40 := Cash.Proof.hmul _ _ _ _ _ q11 q32 (Cash.Proof.mulL _ _ _ _ _ _ q36 q34 q39)
   have q41 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre q2 1 Cash.Proof.eps)
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d _ _ _ 1 q41) rfl
   have q43 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 d) (@Cash.Proof.normAtom ℝ q3 q2) q42
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ d _ _ _ 1 (@Cash.Proof.preL ℝ _ q2 _ _ _ 1 q33)) rfl
   have q45 := Cash.Proof.normMul _ _ _ _ _ q43 (@Cash.Proof.normAtom ℝ q3 (b⁻¹)) q44
   have q46 := Eq.trans (@Cash.Rules.div_rule ℝ q3 (d * q2) b) q45
   have q47 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre ε 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 ε) q47
   have q49 := Cash.Proof.normSub _ _ _ _ _ q46 q48 (@Cash.Proof.aj ℝ _ _ _)
   let q52 := Cash.Proof.pre ε⁻¹ 1 Cash.Proof.eps
   have q53 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q52)
   have q54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (ε⁻¹)) q13 q53
   have q56 := fun (q51 : 0 < ε⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q54 q51
   let q58 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps)
   have q59 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q48 (@Cash.Proof.azl ℝ q3 q58)
   have q61 := fun (q57 : ε ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q59 q57
   have q62 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 ε))
   have q64 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q65 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
   have q66 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ε) q64 q65
   have q67 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q66 he
   have q68 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre ε 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q70 := fun (q63 : Cash.Proof.Holds Cash.Proof.Kind.ge q58) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q63 q67 q68)
   have q71 := Or.resolve_right (Or.imp q56 q61 (And.left q62)) q70
   have q72 := Cash.Proof.preL (b⁻¹) _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q52)
   have q73 := Cash.Proof.preL d _ _ _ 1 (Cash.Proof.preL q2 _ _ _ 1 q72)
   have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q73 rfl
   have q75 := Cash.Proof.preL ε _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q52)
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q75 rfl
   have q77 := Cash.Proof.mulL _ _ _ _ _ _ q74 q76 (@Cash.Proof.aj ℝ _ _ _)
   have q80 := fun (q78 : ε = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q59 q78
   let q82 := Cash.Proof.pre ε 1 q52
   have q83 := @Cash.Proof.cLeaf ℝ q3 q82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q75 rfl
   have q85 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ε) (@Cash.Proof.normAtom ℝ q3 (ε⁻¹)) q84
   have q86 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q82)
   have q87 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (Cash.Proof.normNeg _ _ _ q85 q83) q86
   have q89 := fun (q81 : ε * ε⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q87 q81
   have q92 := fun (q90 : Cash.Proof.Holds Cash.Proof.Kind.eq q58) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q90 q67 q68)
   have q93 := Or.resolve_left (Or.imp q80 q89 (And.right (And.right q62))) q92
   have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
   have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q82) rfl
   have q96 := Cash.Proof.mulL _ _ _ _ _ _ q94 q95 (@Cash.Proof.aj ℝ _ _ _)
   have q99 := fun (q97 : b = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q22 q97
   have q101 := @Cash.Proof.cLeaf ℝ q3 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q102 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ b _ _ _ _ (@Cash.Proof.normAtom ℝ q3 b) (@Cash.Proof.normAtom ℝ q3 (b⁻¹)) q34) q101
   have q103 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q38)
   have q104 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q102 q103
   have q106 := fun (q100 : b * b⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q104 q100
   have q109 := fun (q107 : Cash.Proof.Holds Cash.Proof.Kind.eq q21) => have q108 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q107 q28 q29 :); (Cash.Proof.hfalse q108 :)
   have q110 := Or.resolve_left (Or.imp q99 q106 (And.right (And.right q25))) q109
   have q111 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q93 q96) q110 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.azl ℝ _ _))
   have q113 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ d _ q52 _ 1 (@Cash.Proof.preL ℝ _ q2 _ q52 q52 1 (@Cash.Proof.epsL ℝ q3 q52))) rfl
   have q114 := Cash.Proof.normMul _ _ _ _ _ q43 (@Cash.Proof.normAtom ℝ q3 (ε⁻¹)) q113
   have q115 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre d 1 (Cash.Proof.pre q2 1 q52)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q116 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 q4 ε) q114) q115
   have q117 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q5) q116 (@Cash.Proof.aj ℝ _ _ _)
   have q118 := And.left (And.right (@Cash.Rules.max_rule ℝ q3 0 (q4 / ε)))
   have q119 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q117 q118
   have q120 := @Cash.Proof.preL ℝ _ (b⁻¹) Cash.Proof.eps q6 q6 1 (@Cash.Proof.epsL ℝ q3 q6)
   have q121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q120 (@Eq.refl Bool true)
   have q122 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preR ℝ _ d _ _ _ 1 (@Cash.Proof.preR ℝ _ q2 _ q52 _ 1 q72)) rfl
   have q123 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q37) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre d 1 (Cash.Proof.pre q2 1 (Cash.Proof.pre b⁻¹ 1 q52))))
   have q124 := Cash.Proof.hmul _ _ _ _ _ q32 q119 (Cash.Proof.mulR _ _ _ _ _ _ q121 q122 q123)
   have q127 := fun (q1 : ¬d * q2 / b < ε) => have q50 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q49 (@Cash.Proof.negLT ℝ _ _ ε q1) :); have q112 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _
     (Cash.Proof.hmul _ _ _ _ _ q50 q71 q77) q111 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q82 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
     have q125 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q112 q124 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _))
     (@Cash.Proof.aj ℝ _ _ _)) :); have q126 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q40 q125 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q101 (@Cash.Proof.cLeaf ℝ _ q37 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q126 :)
   exact Classical.byContradiction q127)

/-- Error preparation at arbitrary extra sites. -/
lemma promise_error (hc : c ∈ T) (u : ℕ → F.M) :
    ∃ (a : ℕ → ℝ) (R : Recipe F T),
      Promise T (fun n => n) (fun n => ⟨u n,a n⟩) R := by
  choose a ha hb using fun n => gap_small (c n) (u n) n _ (slack_pos n)
  refine ⟨a,promising (c := c) (Eventually.of_forall fun n => ?_)⟩
  refine ⟨⟨ha n,to_level hc _,le_rfl,fun h g => (g h).elim,?_⟩,Nat.cast_nonneg _,hb n⟩
  exact fun _ _ h g _ => .inr (.inl (g.trans h.symm))

variable {x h : ℝ} {f : Fence F}

/-- Width-cancellation alternatives available here. -/
def Allowed (T : Lines F) (x h : ℝ) (f : Fence F) :=
  (∃ a : ℕ → ℝ, (fun n => (⟨f.loc x n, a n⟩ : Pair F.M)) ∈ T) ∨
    (T = {axis F x h} ∧ ∃ r, f = east F r)

lemma spots_level_insert (T : Lines F) (p : Line F.M) (n) :
    spots (level (insert p T) n) = insert (p n).site (spots (level T n)) := by
  simp [level,spots,Set.image_insert_eq]

lemma exact_craft (hc : axis F x h ∈ T) (hf : 0 ≤ f.b) (ok : Allowed T x h f)
    (n) (hn : 0 < n) :
    Craft F (axis F x h n) (f.line x (h-2) n) (level T n)
      (level (insert (f.flip.line x (h-2)) T) n) := by
  refine ⟨?_,to_level hc _,?_,?_,?_⟩
  · change h - 2 - n*f.b < h-1
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q5 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
     have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast n)) q4 q5
     have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (@Cash.Rules.natNonneg ℝ q3 n)
     have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q9 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre f.b 1 Cash.Proof.eps))
     have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 f.b) q8 q9
     have q11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 hf
     have q12 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre f.b 1 Cash.Proof.eps)
     have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast n) _ _ _ 1 q12) rfl
     have q14 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 2) q14
     have q16 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre h 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
     have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 h) q15 q16
     have q18 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast n) 1 (Cash.Proof.pre f.b 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast n)) (@Cash.Proof.normAtom ℝ q3 f.b) q13) q18
     have q20 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 (Cash.Proof.pre f.b 1 Cash.Proof.eps)))
     have q21 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 (Cash.Proof.pre f.b 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨1, 0, 0⟩
       (Cash.Proof.pre h 1 Cash.Proof.eps))
     have q22 := Cash.Proof.normSub _ _ _ _ _ q17 q19 (Cash.Proof.left0 _ _ _ _ _ q20 q21)
     have q23 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q24 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre h 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q25 := Cash.Proof.both _ _ _ _ _ _ _ q23 q24 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ h _ _ _ _ (@Cash.Proof.normAtom ℝ q3 h) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) q25
     have q27 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q28 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 (Cash.Proof.pre f.b 1 Cash.Proof.eps)))
     have q29 := @Cash.Proof.azr ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 (Cash.Proof.pre f.b 1 Cash.Proof.eps))))
     have q30 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q27 q28) q24 q29
     have q34 := fun (q1 : ¬h - 2 - Nat.cast n * f.b < h - 1) => have q31 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q22 q26 q30) (@Cash.Proof.negLT ℝ _ _ _ q1) :); have q32 := (Cash.Proof.hadd _ _ _ _ _
       (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q31 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); have q33 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _
       (Cash.Proof.hmul _ _ _ _ _ q7 q11 q13) q32 q18 :); (Cash.Proof.hfalse q33 :)
     exact Classical.byContradiction q34)
  · simp [level]
  · intro p hp hnot k
    rw [level,Finset.image_insert] at hp
    rcases Finset.mem_insert.mp hp with rfl|h'
    · rw [Fence.line_profile,Fence.line_profile,axis_profile]
      simp only [Fence.flip,inner_neg_left]
      (set_option backward.isDefEq.respectTransparency false in
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q3 := h - 2 + x * WithLp.fst k + Nat.cast n * (-⟪f.u, k⟫ - -f.b)
       let q4 := h - 2 + x * WithLp.fst k + Nat.cast n * (⟪f.u, k⟫ - f.b)
       let q5 := min q3 q4
       let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       have q7 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (WithLp.fst k) 1 Cash.Proof.eps)
       have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL x _ _ _ 1 q7) rfl
       have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 x) (@Cash.Proof.normAtom ℝ q6 (WithLp.fst k)) q8
       have q10 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 2) q10
       let q12 := Cash.Proof.pre h 1 Cash.Proof.eps
       let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
       have q14 := @Cash.Proof.ajs ℝ q6 q13 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
       have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 h) q11 q14
       let q16 := Cash.Proof.pre x 1 (Cash.Proof.pre (WithLp.fst k) 1 Cash.Proof.eps)
       let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
       have q18 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q17
       have q19 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q17) q13
       have q20 := Cash.Proof.normAdd _ _ _ _ _ q15 q9 (Cash.Proof.left0 _ _ _ _ _ q18 q19)
       let q21 := Cash.Proof.pre f.b 1 Cash.Proof.eps
       have q22 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q21)
       have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q22 rfl
       let q24 := Cash.Proof.pre ⟪f.u, k⟫ 1 Cash.Proof.eps
       have q25 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q24)
       have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
       let q27 := Cash.Proof.pre (Nat.cast n) 1 q21
       let q28 := Cash.Proof.leaf ⟨0, 1, 0⟩ q27
       let q29 := Cash.Proof.pre (Nat.cast n) 1 q24
       let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
       have q31 := Cash.Proof.mulR _ _ _ _ _ _ q23 q26 (@Cash.Proof.ajs ℝ q6 q28 q30)
       have q32 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast n)) (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
         (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) q31
       have q33 := Cash.Proof.normAdd _ _ _ _ _ q20 q32 (@Cash.Proof.both ℝ _ _ q13 q30 q28 _ _ _ (@Cash.Proof.left1 ℝ _ _ q17 q30 _ _ (@Cash.Proof.aj ℝ _ q17 q30) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.ajs ℝ _ q13 q28)
         (@Cash.Proof.aj ℝ _ _ _))
       let q34 := Cash.Proof.pre q5 1 Cash.Proof.eps
       have q35 := @Cash.Proof.cLeaf ℝ q6 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q36 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q5) q35
       let q37 := Cash.Proof.leaf ⟨0, 1, 0⟩ q34
       let q38 := Cash.Proof.node q13 q37
       have q39 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q13 q37) (@Cash.Proof.aj ℝ q6 q28 q38)
       let q40 := Cash.Proof.node q17 q30
       let q41 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q40
       let q42 := Cash.Proof.node q28 q38
       have q43 := Cash.Proof.left1 _ _ _ _ _ q39 (@Cash.Proof.aj ℝ q6 q41 q42)
       let q44 := min q3 q4
       have q45 := @And.right (q44 ≤ q3) (q44 ≤ q4 ∧ (q44 = q3 ∨ q44 = q4)) (@Cash.Rules.min_rule ℝ q6 q3 q4)
       have q46 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q33 q36 q43) (And.left q45)
       have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
       have q48 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl) q47
       have q49 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 h) q9 (@Cash.Proof.ajs ℝ q6 q13 q17)
       have q50 := @Cash.Proof.cLeaf ℝ q6 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q51 := @Cash.Proof.cLeaf ℝ q6 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q52 := Cash.Proof.both _ _ _ _ _ _ _ q50 q51 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       let q53 := Cash.Proof.leaf ⟨1, 0, 0⟩ q34
       let q54 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
       let q55 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
       let q56 := Cash.Proof.node q54 q53
       have q57 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q53 q54) (@Cash.Proof.aj ℝ q6 q55 q56)
       have q58 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q5) (Cash.Proof.normNeg _ _ _ q49 q52) q57
       have q60 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q6 q16) rfl
       have q61 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q6 q12) rfl
       have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q34) (@Eq.refl Bool true)
       let q63 := Cash.Proof.leaf ⟨0, 2, 0⟩ q12
       let q64 := Cash.Proof.leaf ⟨2, 0, 0⟩ q34
       have q65 := Cash.Proof.mulL _ _ _ _ _ _ q61 q62 (@Cash.Proof.aj ℝ q6 q63 q64)
       let q66 := Cash.Proof.leaf ⟨0, 2, 0⟩ q16
       let q67 := Cash.Proof.node q63 q64
       have q68 := Cash.Proof.mulL _ _ _ _ _ _ q60 q65 (@Cash.Proof.aj ℝ q6 q66 q67)
       have q71 := @Cash.Proof.cLeaf ℝ q6 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q72 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 f.b) q71
       have q73 := @Cash.Proof.cLeaf ℝ q6 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q74 := @Cash.Proof.cLeaf ℝ q6 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q75 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (⟪f.u, k⟫)) q74
       have q76 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q24) (Cash.Proof.leaf ⟨1, 0, 0⟩ q21)
       have q77 := Cash.Proof.normSub _ _ _ _ _ q75 (Cash.Proof.normNeg _ _ _ q72 q73) q76
       have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
       have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q25 rfl
       let q80 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
       let q81 := Cash.Proof.leaf ⟨0, 1, 0⟩ q29
       have q82 := Cash.Proof.mulR _ _ _ _ _ _ q78 q79 (@Cash.Proof.ajs ℝ q6 q80 q81)
       have q83 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast n)) q77 q82
       have q84 := Cash.Proof.normAdd _ _ _ _ _ q20 q83 (@Cash.Proof.both ℝ _ _ q13 q81 q80 _ _ _ (@Cash.Proof.left1 ℝ _ _ q17 q81 _ _ (@Cash.Proof.aj ℝ _ q17 q81) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.ajs ℝ _ q13 q80)
         (@Cash.Proof.aj ℝ _ _ _))
       have q85 := Cash.Proof.normSub _ _ _ _ _ q84 q36 (@Cash.Proof.left1 ℝ _ _ _ q37 _ _ (@Cash.Proof.left1 ℝ _ q80 q13 q37 q38 _ (@Cash.Proof.aj ℝ q6 q13 q37) (@Cash.Proof.aj ℝ _ q80 q38)) (@Cash.Proof.aj ℝ _ _ _))
       have q86 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q85 (And.left (@Cash.Rules.min_rule ℝ q6 q3 q4))
       have q87 := @Cash.Proof.aLeaf ℝ q6 Cash.Proof.eps (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q88 := @Cash.Proof.aLeaf ℝ q6 q16 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q89 := Cash.Proof.node q55 q81
       have q90 := @Cash.Proof.right0 ℝ _ q17 q81 q66 q55 q89 q88 (@Cash.Proof.aj ℝ q6 q55 q81)
       have q91 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q89
       have q92 := @Cash.Proof.aLeaf ℝ q6 q12 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q93 := @Cash.Proof.aLeaf ℝ q6 q34 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q94 := @Cash.Proof.both ℝ _ q63 q64 q13 q37 q54 q53 q56 q92 q93 (@Cash.Proof.aj ℝ q6 q54 q53)
       let q95 := Cash.Proof.node q80 q56
       have q96 := @Cash.Proof.right1 ℝ _ q80 q38 q67 q56 q95 q94 (@Cash.Proof.aj ℝ q6 q80 q56)
       let q97 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q89
       have q98 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q87 q90 q91) q96 (@Cash.Proof.aj ℝ q6 q97 q95)
       have q100 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q101 := @Cash.Proof.cLeaf ℝ q6 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q102 := @Cash.Proof.both ℝ _ q17 q30 q55 q81 Cash.Proof.z Cash.Proof.z Cash.Proof.z q50 q101 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q103 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q40 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q89 Cash.Proof.z Cash.Proof.z Cash.Proof.z q100 q102 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q104 := @Cash.Proof.cLeaf ℝ q6 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q105 := @Cash.Proof.cLeaf ℝ q6 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q106 := @Cash.Proof.both ℝ _ q13 q37 q54 q53 Cash.Proof.z Cash.Proof.z Cash.Proof.z q51 q105 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q107 := @Cash.Proof.both ℝ _ q28 q38 q80 q56 Cash.Proof.z Cash.Proof.z Cash.Proof.z q104 q106 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q108 := @Cash.Proof.both ℝ _ q41 q42 q97 q95 Cash.Proof.z Cash.Proof.z Cash.Proof.z q103 q107 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q110 := fun (q1 : ¬q5 ≤ h + x * WithLp.fst k) => have q59 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q58 (Cash.Proof.negLE _ _ _ q1) :); have q69 := (Cash.Proof.hmul _ _ _ _ _ q59 (@Cash.Proof.hpos ℝ q6
         (⟨2, 0, 0⟩) rfl) q68 :); have q70 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q48 q69 (@Cash.Proof.right0 ℝ _ q66 q67 _ _ _ (@Cash.Proof.aj ℝ _ _ q66) (@Cash.Proof.aj ℝ _ _ q67)) :);
         have q99 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q70 q86 q98 :); have q109 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q46 q99 q108 :); (Cash.Proof.hfalse q109 :)
       exact Classical.byContradiction q110)
    · exact (hnot h').elim

  · intro A s hA hB hm
    rcases ok with ⟨a,ha⟩ | ⟨rfl,r,rfl⟩
    · left
      rw [hA,hm]
      exact ⟨_,to_level ha n,rfl⟩
    · rw [spots_level_insert,← hA] at hB
      have spotsA : A.sites = {Scene.xy x 0} := by
        simp [hA,spots,level,axis,rod]
      right; right
      refine ⟨-(n:ℝ)+x,x,n+x,by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                 have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 x) q3
                                 let q5 : ℝ := Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps
                                 have q6 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                 have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ x _ _ _ (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.normAtom ℝ _ x)
                                   (@Cash.Proof.aj ℝ _ _ _)) q4 (Cash.Proof.left1 _ _ _ _ _ q3 q6)
                                 have q9 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                 have q10 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q2) (@Cash.Proof.normOne ℝ q2) q9
                                 have q11 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q12 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q10 q11
                                 have q13 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                 have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q12 q13
                                 have q15 := @Cash.Proof.sendGap ℝ q2 ℕ (Cash.embeddingNat ℝ) 0 n rfl hn
                                 have q16 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                                 have q17 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q14 q15) (Cash.Proof.right0 _ _ _ _ _ q11 q16)
                                 have q18 := @Cash.Proof.cLeaf ℝ q2 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q20 := fun (q1 : ¬-Nat.cast n + x < x) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (Cash.Proof.negLT _ _ _ q1) :);
                                   have q19 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q17 q18 :); (Cash.Proof.hfalse q19 :)
                                 exact Classical.byContradiction q20),by (set_option backward.isDefEq.respectTransparency false in
                                                                          let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                          have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          let q4 : ℝ := Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps
                                                                          have q5 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                                                          have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 x) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ x _ _ _ (@Cash.Proof.normAtom ℝ _ _)
                                                                            (@Cash.Proof.normAtom ℝ q2 x) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                                            (@Cash.Proof.azl ℝ _ _))) (Cash.Proof.right0 _ _ _ _ _ q3 q5)
                                                                          have q8 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                                          have q9 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q2) (@Cash.Proof.normOne ℝ q2) q8
                                                                          have q10 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q11 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q9 q10
                                                                          have q12 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                          have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q11 q12
                                                                          have q14 := @Cash.Proof.sendGap ℝ q2 ℕ (Cash.embeddingNat ℝ) 0 n rfl hn
                                                                          have q15 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                                                          have q16 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q13 q14) (Cash.Proof.right0 _ _ _ _ _ q10 q15)
                                                                          have q17 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          have q19 := fun (q1 : ¬x < Nat.cast n + x) => have q7 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (Cash.Proof.negLT _ _ _ q1) :);
                                                                            have q18 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q16 q17 :); (Cash.Proof.hfalse q18 :)
                                                                          exact Classical.byContradiction q19),spotsA,?_,?_⟩
      · change s.B.sites = insert ((west F r).loc x n) A.sites at hB
        rw [hB,west_loc,core_xy,spotsA,Set.pair_comm]
      · rw [hm]; exact (east_loc ..).trans (core_xy ..)

lemma promise_exact (hc : axis F x h ∈ T) (hf : 0 ≤ f.b) (ok : Allowed T x h f) :
    ∃ R : Recipe F T, Promise (insert (f.flip.line x (h-2)) T) (fun _ => 0) (f.line x (h-2)) R :=
  promising ((eventually_gt_atTop 0).mono fun n hn =>
    ⟨exact_craft hc hf ok n hn,le_rfl,by rw [zero_mul]; exact slack_pos n⟩)

end OAI.NumberTheory.RankCircuits.Virtual
