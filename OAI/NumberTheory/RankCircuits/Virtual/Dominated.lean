-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Virtual.Split
public import OAI.NumberTheory.RankCircuits.Momentum.Absolute

/-!
# Pay at most the limiting excess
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

/-- DCT upper bound with small-momentum protection. -/
lemma upper_integral {I : Type*} {l : Filter I} [l.IsCountablyGenerated]
    {f : I → F.M → ℝ} {g : F.M → ℝ}
    (hg : Integrable g (Λ F.M)) (g0 : ∀ k, 0 ≤ g k) (cf : ∀ i, Continuous (f i))
    {C : ℝ} (upper : ∀ᶠ i in l, ∀ k, f i k ≤ C)
    (zero : ∀ᶠ p in l ×ˢ 𝓝 (0 : F.M), f p.1 p.2 ≤ 0)
    (excess : ∀ᵐ k ∂(Λ F.M), ∀ r > g k, ∀ᶠ i in l, f i k < r)
    {b} (hb : (∫ k, g k ∂Λ F.M) < b) :
    ∀ᶠ i in l, (∫ k, max 0 (f i k) ∂Λ F.M) ≤ b := by
  obtain ⟨p,hp,q,hq,h⟩ := eventually_prod_iff.mp zero
  obtain ⟨s,hs,hball⟩ := Metric.eventually_nhds_iff.mp hq
  let U := {k : F.M | s/2 < ‖k‖}
  let bound := fun k => g k + U.indicator (fun _ => |C|) k
  have ib : Integrable bound (Λ F.M) :=
    hg.add ((integrable_indicator_iff (measurableSet_lt measurable_const measurable_norm)).mpr
      (integrableOn_const (Λ_tail_lt_top _ (half_pos hs)).ne))
  let w := fun i k => max (g k) (f i k)
  have meas (i) : AEStronglyMeasurable (w i) (Λ F.M) :=
    hg.1.sup (cf i).aestronglyMeasurable
  have bd : ∀ᶠ i in l, ∀ᵐ k ∂Λ F.M, ‖w i k‖ ≤ bound k := by
    filter_upwards [hp, upper] with i hi hu
    apply Eventually.of_forall; intro k
    unfold w bound
    by_cases hk : k ∈ U
    · rw [indicator_of_mem hk]; (set_option backward.isDefEq.respectTransparency false in
                                 let qq2 := max (g k) (f i k)
                                 let qq4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                 let qq5 := Cash.Proof.pre |qq2| 1 Cash.Proof.eps
                                 have qq6 := @Cash.Proof.cLeaf ℝ qq4 qq5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 (|qq2|)) qq6
                                 let qq8 := Cash.Proof.pre qq2 1 Cash.Proof.eps
                                 let qq9 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq8
                                 let qq10 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq5
                                 have qq11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) qq7 (@Cash.Proof.ajs ℝ qq4 qq9 qq10)
                                 have qq13 := fun (qq3 : |qq2| = qq2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq11 qq3
                                 have qq15 := @Cash.Proof.cLeaf ℝ qq4 qq8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) qq15
                                 let qq17 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq8
                                 have qq18 := Cash.Proof.normSub _ _ _ _ _ qq16 qq7 (@Cash.Proof.ajs ℝ qq4 qq17 qq10)
                                 have qq20 := fun (qq14 : |qq2| = -qq2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq18 qq14
                                 have qq21 := And.right (And.right (@Cash.Rules.abs_rule ℝ qq4 qq2))
                                 have qq23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq4) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                 let qq24 := Cash.Proof.pre (g k) 1 Cash.Proof.eps
                                 have qq25 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq24)
                                 have qq26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (g k)) qq23 qq25
                                 have qq27 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq26 (g0 k)
                                 have qq28 := Eq.trans (Cash.Rules.realNorm qq2) (@Cash.Proof.normAtom ℝ qq4 (|qq2|))
                                 let qq29 := Cash.Proof.pre |C| 1 Cash.Proof.eps
                                 have qq30 := @Cash.Proof.cLeaf ℝ qq4 qq29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq31 := @Cash.Proof.cLeaf ℝ qq4 qq24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq32 := Cash.Proof.both _ _ _ _ _ _ _ qq30 qq31 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                 have qq33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (g k)) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.ajs ℝ _ _ _)) qq32
                                 let qq34 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq5
                                 have qq35 := @Cash.Proof.aj ℝ qq4 qq34 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq29)
                                 have qq36 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.node qq34 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq29)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq24)
                                 have qq37 := Cash.Proof.normSub _ _ _ _ _ qq28 qq33 (Cash.Proof.right0 _ _ _ _ _ qq35 qq36)
                                 have qq39 := And.left (And.right (@Cash.Rules.abs_rule ℝ qq4 C))
                                 have qq40 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre C 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq41 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 C) qq40
                                 have qq42 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq29) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre C 1 Cash.Proof.eps))
                                 have qq43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (|C|)) qq41 qq42
                                 have qq44 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq43 qq39
                                 have qq47 := fun (qq45 : max (g k) (f i k) = g k) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ qq2 _ qq17 _ (@Cash.Proof.normAtom ℝ qq4 (g k)) qq16
                                   (@Cash.Proof.ajs ℝ _ _ qq17)) qq45
                                 have qq50 := fun (qq48 : max (g k) (f i k) = f i k) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ qq2 _ qq17 _ (@Cash.Proof.normAtom ℝ _ _) qq16 (@Cash.Proof.ajs ℝ _ _ qq17)) qq48
                                 have qq51 := And.right (@Cash.Rules.max_rule ℝ qq4 (g k) (f i k))
                                 have qq53 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq4) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                 have qq54 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq29)
                                 have qq55 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (|C|)) qq53 qq54
                                 have qq56 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq55 (And.left (@Cash.Rules.abs_rule ℝ qq4 C))
                                 have qq59 := @Cash.Proof.cLeaf ℝ qq4 qq8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have qq60 := Cash.Proof.both _ _ _ _ _ _ _ qq59 qq31 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                 have qq64 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (f i k) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq65 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 (f i k)) qq64
                                 have qq66 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (f i k) 1 Cash.Proof.eps))
                                 have qq67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 C) qq65 qq66
                                 have qq68 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq67 (hu k)
                                 have qq76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq29) rfl
                                 have qq77 := Cash.Proof.hmul _ _ _ _ _ qq56 (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 1⟩) rfl) qq76
                                 have qq78 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq24) rfl
                                 have qq79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq5) rfl
                                 have qq80 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq29) rfl
                                 have qq81 := Cash.Proof.mulL _ _ _ _ _ _ qq79 qq80 (@Cash.Proof.aj ℝ _ _ _)
                                 have qq82 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ qq5) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq29)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq24)
                                 have qq85 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq5) rfl
                                 have qq86 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq8) rfl
                                 have qq87 := Cash.Proof.mulL _ _ _ _ _ _ qq85 qq86 (@Cash.Proof.aj ℝ _ _ _)
                                 have qq88 := And.left (@Cash.Rules.max_rule ℝ qq4 (g k) (f i k))
                                 have qq89 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq2 _ qq9 _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (g k)) qq31)
                                   (@Cash.Proof.aj ℝ _ qq9 _)) qq88
                                 have qq90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq8) rfl
                                 have qq91 := Cash.Proof.mulL _ _ _ _ _ _ qq90 qq78 (@Cash.Proof.aj ℝ _ _ _)
                                 have qq92 := Cash.Proof.hmul _ _ _ _ _ qq89 (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 1⟩) rfl) qq91
                                 have qq94 := @Cash.Proof.cLeaf ℝ qq4 qq5 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                 have qq95 := @Cash.Proof.aLeaf ℝ qq4 qq24 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
                                 have qq96 := @Cash.Proof.azl ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq24)
                                 have qq101 := fun (qq1 : ¬‖qq2‖ ≤ g k + |C|) => have qq38 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq37 (Cash.Proof.negLE _ _ _ qq1) :); have qq57 := (Cash.Proof.hadd _ _ _ _ _ qq56 qq38
                                   (@Cash.Proof.right0 ℝ _ _ _ _ qq34 _ (@Cash.Proof.right1 ℝ _ qq34 _ _ _ qq34 qq30 (@Cash.Proof.azr ℝ _ qq34)) (@Cash.Proof.aj ℝ _ qq34 _)) :); have qq74 := (fun (qq22 : Cash.Proof.Holds Cash.Proof.Kind.eq
                                   (Cash.Proof.node qq10 qq9)) => have qq58 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq57 qq22 (@Cash.Proof.both ℝ _ qq34 _ qq10 qq9 _ _ _ qq6 (@Cash.Proof.ajs ℝ _ _ qq9) (@Cash.Proof.azl ℝ _ _)) :);
                                   have qq62 := (fun (qq52 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node qq17 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq24))) => have qq61 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq52 qq58 qq60 :);
                                   (Cash.Proof.hfalse qq61 :) :); have qq63 := (Or.resolve_left (Or.imp qq47 qq50 (And.right qq51)) qq62 :); have qq69 := (Cash.Proof.hadd _ _ _ _ _ qq63 qq68 (@Cash.Proof.left1 ℝ _ qq17 _ _ _ _
                                   (@Cash.Proof.right0 ℝ _ _ _ _ _ _ qq64 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ qq17 _)) :); have qq70 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq44 qq69 (@Cash.Proof.left1 ℝ _ _ _ _ qq17 _
                                   (@Cash.Proof.right1 ℝ _ qq17 _ _ _ qq17 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ qq17)) (@Cash.Proof.aj ℝ _ _ qq17)) :); have qq71 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq22 qq70
                                   (@Cash.Proof.both ℝ _ qq10 qq9 _ qq17 _ _ _ (@Cash.Proof.aj ℝ _ qq10 _) qq15 (@Cash.Proof.azr ℝ _ _)) :); have qq72 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq38 qq71 (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                   (@Cash.Proof.both ℝ _ qq34 _ qq10 _ _ _ _ qq6 (@Cash.Proof.cLeaf ℝ _ qq29 _ _ rfl) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ _)) :);
                                   have qq73 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq27 qq72 qq31 :); (Cash.Proof.hfalse qq73 :) :); have qq83 := (Cash.Proof.hmul _ _ _ _ _ qq38 (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 1⟩) rfl)
                                   (Cash.Proof.mulL _ _ _ _ _ _ qq81 qq78 qq82) :); have qq84 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq77 qq83 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _
                                   (@Cash.Proof.cLeaf ℝ _ qq29 _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have qq99 := (fun (qq75 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node qq10 qq17)) =>
                                   have qq93 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ qq75 qq87) qq92 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq8 _ _ rfl)
                                   (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have qq97 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq84 qq93 (Cash.Proof.both _ _ _ _ _ _ _ qq94 qq95 qq96) :);
                                   have qq98 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq27 qq97 qq31 :); (Cash.Proof.hfalse qq98 :) :); (Or.elim (Or.imp qq13 qq20 (And.right qq21)) qq74 qq99 :)
                                 exact Classical.byContradiction qq101)
    · rw [indicator_of_notMem hk]
      have hk' : dist k 0 < s := by
        rw [dist_zero_right]; exact (le_of_not_gt hk).trans_lt (half_lt_self hs)
      have hz : f i k ≤ 0 := h hi (hball hk')
      (set_option backward.isDefEq.respectTransparency false in
       let qq2 := max (g k) (f i k)
       let qq4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       let qq5 := Cash.Proof.pre |qq2| 1 Cash.Proof.eps
       have qq6 := @Cash.Proof.cLeaf ℝ qq4 qq5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 (|qq2|)) qq6
       let qq8 := Cash.Proof.pre qq2 1 Cash.Proof.eps
       let qq9 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq8
       let qq10 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq5
       have qq11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) qq7 (@Cash.Proof.ajs ℝ qq4 qq9 qq10)
       have qq13 := fun (qq3 : |qq2| = qq2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq11 qq3
       have qq15 := @Cash.Proof.cLeaf ℝ qq4 qq8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) qq15
       let qq17 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq8
       have qq18 := Cash.Proof.normSub _ _ _ _ _ qq16 qq7 (@Cash.Proof.ajs ℝ qq4 qq17 qq10)
       have qq20 := fun (qq14 : |qq2| = -qq2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq18 qq14
       have qq21 := And.right (And.right (@Cash.Rules.abs_rule ℝ qq4 qq2))
       have qq23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq4) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
       let qq24 := Cash.Proof.pre (g k) 1 Cash.Proof.eps
       have qq25 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq24)
       have qq26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (g k)) qq23 qq25
       have qq27 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq26 (g0 k)
       have qq30 := fun (qq28 : max (g k) (f i k) = g k) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ qq2 _ qq17 _ (@Cash.Proof.normAtom ℝ qq4 (g k)) qq16 (@Cash.Proof.ajs ℝ _ _ qq17)) qq28
       have qq33 := fun (qq31 : max (g k) (f i k) = f i k) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ qq2 _ qq17 _ (@Cash.Proof.normAtom ℝ _ _) qq16 (@Cash.Proof.aj ℝ _ _ qq17)) qq31
       have qq34 := And.right (@Cash.Rules.max_rule ℝ qq4 (g k) (f i k))
       have qq36 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (g k)) (@Cash.Proof.normZero ℝ qq4) qq25
       have qq37 := @Cash.Proof.cLeaf ℝ qq4 qq24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq38 := Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.realNorm qq2) (@Cash.Proof.normAtom ℝ qq4 (|qq2|))) (Cash.Proof.normNeg _ _ _ qq36 qq37) (@Cash.Proof.aj ℝ _ _ _)
       have qq41 := @Cash.Proof.cLeaf ℝ qq4 qq8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have qq42 := Cash.Proof.both _ _ _ _ _ _ _ qq41 qq37 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
       have qq47 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (f i k) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 (f i k)) qq47
       have qq49 := @Cash.Proof.azl ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (f i k) 1 Cash.Proof.eps))
       have qq50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq4) qq48 qq49
       have qq51 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq50 hz
       have qq57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq5) rfl
       have qq58 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq24) rfl
       have qq59 := Cash.Proof.mulL _ _ _ _ _ _ qq57 qq58 (@Cash.Proof.aj ℝ _ _ _)
       have qq61 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq5) rfl
       have qq62 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq8) rfl
       have qq63 := Cash.Proof.mulL _ _ _ _ _ _ qq61 qq62 (@Cash.Proof.aj ℝ _ _ _)
       have qq64 := And.left (@Cash.Rules.max_rule ℝ qq4 (g k) (f i k))
       have qq65 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq2 _ qq9 _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (g k)) qq37) (@Cash.Proof.aj ℝ _ qq9 _)) qq64
       have qq66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq8) rfl
       have qq67 := Cash.Proof.mulL _ _ _ _ _ _ qq66 qq58 (@Cash.Proof.aj ℝ _ _ _)
       have qq68 := Cash.Proof.hmul _ _ _ _ _ qq65 (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 1⟩) rfl) qq67
       have qq70 := @Cash.Proof.cLeaf ℝ qq4 qq5 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
       have qq71 := @Cash.Proof.aLeaf ℝ qq4 qq24 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
       have qq72 := @Cash.Proof.azl ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq24)
       have qq77 := fun (qq1 : ¬‖qq2‖ ≤ g k + 0) => have qq39 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq38 (Cash.Proof.negLE _ _ _ qq1) :); have qq55 := (fun (qq22 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node qq10 qq9)) =>
         have qq40 := (Cash.Proof.hadd _ _ _ _ _ qq39 qq22 (@Cash.Proof.both ℝ _ _ _ qq10 qq9 _ _ _ qq6 (@Cash.Proof.ajs ℝ _ _ qq9) (@Cash.Proof.azl ℝ _ _)) :); have qq44 := (fun (qq35 : Cash.Proof.Holds Cash.Proof.Kind.eq
         (Cash.Proof.node qq17 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq24))) => have qq43 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq35 qq40 qq42 :); (Cash.Proof.hfalse qq43 :) :); have qq45 := (Or.resolve_left (Or.imp qq30 qq33
         (And.right qq34)) qq44 :); have qq46 := (Cash.Proof.hadd _ _ _ _ _ qq45 qq39 (@Cash.Proof.both ℝ _ _ qq17 _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ qq17 _) (@Cash.Proof.aj ℝ _ _ _)) :);
         have qq52 := (Cash.Proof.hadd _ _ _ _ _ qq22 qq51 (@Cash.Proof.left0 ℝ _ qq10 qq9 _ _ _ (@Cash.Proof.ajs ℝ _ qq10 _) (@Cash.Proof.aj ℝ _ _ qq9)) :);
         have qq53 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq46 qq52 (@Cash.Proof.both ℝ _ _ _ _ qq9 _ _ _ (@Cash.Proof.both ℝ _ _ _ _ qq10 _ _ _ qq47 qq6 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z))
         (@Cash.Proof.left0 ℝ _ qq17 _ qq9 _ _ qq41 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) :); have qq54 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq27 qq53 qq37 :); (Cash.Proof.hfalse qq54 :) :);
         have qq60 := (Cash.Proof.hmul _ _ _ _ _ qq39 (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 1⟩) rfl) qq59 :); have qq75 := (fun (qq56 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node qq10 qq17)) =>
         have qq69 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ qq56 qq63) qq68 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq8 _ _ rfl) (@Cash.Proof.azl ℝ _ _))
         (@Cash.Proof.aj ℝ _ _ _)) :); have qq73 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq60 qq69 (Cash.Proof.both _ _ _ _ _ _ _ qq70 qq71 qq72) :);
         have qq74 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq27 qq73 qq37 :); (Cash.Proof.hfalse qq74 :) :); (Or.elim (Or.imp qq13 qq20 (And.right qq21)) qq55 qq75 :)
       exact Classical.byContradiction qq77)
  have lim : ∀ᵐ k ∂Λ F.M, Tendsto (fun i => w i k) l (𝓝 (g k)) := excess.mono fun k hx =>
    tendsto_order.2 ⟨fun _ hr => Eventually.of_forall fun _ => hr.trans_le (le_max_left ..),
      fun _ hr => (hx _ hr).mono fun _ hi => max_lt hr hi⟩

  have tend := tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall meas) bd ib lim
  filter_upwards [bd,tend.eventually (ge_mem_nhds hb)] with i hi hle
  exact le_trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => le_max_left ..)
    (ib.mono' (meas i) hi) (Eventually.of_forall fun k => max_le_max (g0 k) le_rfl)) hle

lemma wall_null {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {u : E} (hu : u ≠ 0) (b : ℝ) :
    ∀ᵐ k ∂Λ E, ⟪u,k⟫ ≠ b := by
  let wall : AffineSubspace ℝ E := ⟨{k | ⟪u,k⟫ = b}, by
    intro c x y z hx hy hz
    simp only [mem_ofPred_eq,vsub_eq_sub,vadd_eq_add] at *
    rw [inner_add_right,inner_smul_right,inner_sub_right,hx,hy,hz]
    ring⟩
  rw [ae_iff]
  simp only [ne_eq,not_not]
  refine ac_Λ E (Measure.addHaar_affineSubspace _ wall ?_)
  intro h
  have he (k : E) : ⟪u,k⟫ = b := show k ∈ wall from by rw [h]; trivial
  exact hu (inner_self_eq_zero.mp (by rw [he,← he 0,inner_zero_right]))

lemma clean (s : Gates F) :
    ∀ᵐ k ∂Λ F.M, ∀ f ∈ s, ⟪f.u,k⟫ ≠ f.b :=
  (ae_ball_iff s.countable_toSet).mpr fun f _ => wall_null f.ne f.b

lemma escapes (f : Fence F) (x a : ℝ) {k : F.M} (hk : f.b < ⟪f.u,k⟫) :
    Tendsto (fun p : ℕ × F.M => (f.line x a p.1).profile p.2) (atTop ×ˢ 𝓝 k) atTop := by
  simp only [Fence.line_profile]
  have acont : Continuous fun k : F.M => a + x*k.fst := by fun_prop
  have bcont : Continuous fun k : F.M => ⟪f.u,k⟫ - f.b := by fun_prop
  exact ((acont.tendsto k).comp tendsto_snd).add_atTop
    ((tendsto_natCast_atTop_atTop.comp tendsto_fst).atTop_mul_pos (sub_pos.mpr hk)
      ((bcont.tendsto k).comp tendsto_snd))

abbrev Limits := (atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)

/-- Viable local budget `r` for excess at momentum k. Either justified
strictly by one fixed tap or a steep fence exploding. -/
def Witness (s : Gates F) (t : Finset (Pair F.M)) (p : Pair F.M) (k : F.M) (r : ℝ) :=
  (∃ q ∈ t, p.profile k - r < q.profile k) ∨ (∃ f ∈ s, f.b < ⟪f.u,k⟫)

def flat {X : Type} (q : Pair X) : Line X := fun _ => q

variable {s : Gates F} {t : Finset (Pair F.M)} {p : Pair F.M}

/-- The old books selected for strict chip calls suffice. -/
lemma Witness.eventually {k r} (w : Witness s t p k r)
    {A : ℕ → ℕ → Book F.M}
    (fixed : ∀ q ∈ t, ∀ m n k, q.profile k - 2*slack m ≤ (A m n).profile k)
    (steep : ∀ f ∈ s, ∃ x a, ∀ m n k,
      (f.line x a n).profile k - slack m ≤ (A m n).profile k) :
    ∀ᶠ j in Limits ×ˢ 𝓝 k, p.profile j.2 - (A j.1.1 j.1.2).profile j.2 < r := by
  let l := Limits ×ˢ 𝓝 k
  have e : Tendsto (fun j => slack j.1.1) l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_fst.comp tendsto_fst)
  have g (u : Pair F.M) : Tendsto (fun j => u.profile j.2) l (𝓝 (u.profile k)) :=
    ((pair_cont u).tendsto k).comp tendsto_snd
  rcases w with ⟨q,hq,h⟩ | ⟨f,hf,h⟩
  · have ht := ((g p).sub (g q)).add (e.const_mul 2)
    exact (ht.eventually (gt_mem_nhds (a := r) (by (set_option backward.isDefEq.respectTransparency false in
                                                    have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                    let qq3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                    have qq4 := @Cash.Proof.mzr ℝ qq3 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                    have qq5 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq3 2) (@Cash.Proof.normZero ℝ qq3) qq4
                                                    have qq6 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Pair.profile q k) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have qq7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Pair.profile q k)) qq6
                                                    have qq8 := @Cash.Proof.ajs ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Pair.profile p k) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                                      (Pair.profile q k) 1 Cash.Proof.eps))
                                                    have qq9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Pair.profile p k)) qq7 qq8
                                                    have qq10 := @Cash.Proof.azr ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Pair.profile q k) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                                      (Pair.profile p k) 1 Cash.Proof.eps)))
                                                    have qq11 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have qq12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 r) qq11
                                                    have qq13 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ qq9 qq5 qq10) qq12 (@Cash.Proof.aj ℝ _ _ _)
                                                    have qq15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Pair.profile p k)) qq12 (@Cash.Proof.aj ℝ _ _ _)
                                                    have qq16 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Pair.profile p k) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have qq17 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have qq18 := Cash.Proof.both _ _ _ _ _ _ _ qq16 qq17 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                                    have qq19 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Pair.profile q k) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                                      (Pair.profile p k) 1 Cash.Proof.eps))
                                                    have qq20 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Pair.profile q k) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                                      (Pair.profile p k) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps))
                                                    have qq21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Pair.profile q k)) (Cash.Proof.normNeg _ _ _ qq15 qq18) (Cash.Proof.right0 _ _ _ _ _ qq19 qq20)
                                                    have qq22 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq21 h
                                                    have qq24 := fun (qq1 : ¬Pair.profile p k - Pair.profile q k + 2 * 0 < r) => have qq14 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq13 (@Cash.Proof.negLT ℝ _ _ r qq1) :);
                                                      have qq23 := (Cash.Proof.hadd _ _ _ _ _ qq14 qq22 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) qq16
                                                      (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) qq17 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) :); (Cash.Proof.hfalse qq23 :)
                                                    exact Classical.byContradiction qq24)))).mono fun j hj => by
      change p.profile j.2 - q.profile j.2 + 2*slack j.1.1 < r at hj
      (set_option backward.isDefEq.respectTransparency false in
       let qq2 := Pair.profile p j.2
       let qq3 := Book.profile (A j.1.1 j.1.2) j.2
       let qq4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       let qq5 := Cash.Proof.pre (slack j.1.1) 1 Cash.Proof.eps
       have qq6 := @Cash.Proof.cLeaf ℝ qq4 qq5 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have qq7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl)) qq6
       have qq8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (Pair.profile q j.2)) qq7 (@Cash.Proof.aj ℝ _ _ _)
       let qq9 := Cash.Proof.pre (Pair.profile q j.2) 1 Cash.Proof.eps
       have qq10 := @Cash.Proof.cLeaf ℝ qq4 qq9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq11 := @Cash.Proof.cLeaf ℝ qq4 qq5 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have qq12 := Cash.Proof.both _ _ _ _ _ _ _ qq10 qq11 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
       let qq13 := Cash.Proof.pre qq3 1 Cash.Proof.eps
       let qq14 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq9
       let qq15 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq5
       let qq16 := Cash.Proof.node qq14 qq15
       have qq17 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq13) qq16
       have qq18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq3) (Cash.Proof.normNeg _ _ _ qq8 qq12) qq17
       have qq19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq18 (fixed _ hq j.1.1 j.1.2 j.2)
       have qq20 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 r) qq20
       have qq22 := @Cash.Proof.cLeaf ℝ qq4 qq13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let qq23 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq13
       have qq24 := @Cash.Proof.normNeg ℝ _ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq13) qq23 (@Cash.Proof.normAtom ℝ qq4 qq3) qq22
       let qq25 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 1 Cash.Proof.eps)
       have qq26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) qq24 (@Cash.Proof.ajs ℝ qq4 qq25 qq23)
       have qq27 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.node qq23 qq25) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps))
       have qq29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) (@Cash.Proof.normNeg ℝ _ _ _ qq14 (@Cash.Proof.normAtom ℝ qq4 (Pair.profile q j.2)) qq10) (@Cash.Proof.aj ℝ qq4 qq25 qq14)
       have qq30 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq5) rfl
       have qq31 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq4 2) (@Cash.Proof.normAtom ℝ qq4 (slack j.1.1)) qq30
       have qq32 := @Cash.Proof.left1 ℝ _ qq25 qq14 qq15 qq16 (Cash.Proof.node qq25 qq16) (@Cash.Proof.aj ℝ qq4 qq14 qq15) (@Cash.Proof.aj ℝ qq4 qq25 qq16)
       have qq33 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre qq2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq34 := @Cash.Proof.cLeaf ℝ qq4 qq9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have qq35 := Cash.Proof.both _ _ _ _ _ _ _ qq34 qq6 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
       have qq36 := Cash.Proof.both _ _ _ _ _ _ _ qq33 qq35 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
       have qq37 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ qq29 qq31 qq32) qq36
       have qq38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 r) qq37 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
       have qq39 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq38 hj
       have qq42 := fun (qq1 : ¬qq2 - qq3 < r) => have qq28 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq26 qq21 qq27) (@Cash.Proof.negLT ℝ _ _ r qq1) :); have qq40 := (Cash.Proof.hadd _ _ _ _ _ qq28 qq39
         (@Cash.Proof.both ℝ _ _ _ _ _ qq23 _ _ (@Cash.Proof.left1 ℝ _ qq23 qq25 _ _ qq23 qq33 (@Cash.Proof.azr ℝ _ qq23)) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
         (@Cash.Proof.aj ℝ _ qq23 _)) :); have qq41 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq19 qq40 (@Cash.Proof.both ℝ _ _ qq16 qq23 _ _ _ _ qq22 qq35 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) :); (Cash.Proof.hfalse qq41 :)
       exact Classical.byContradiction qq42)
  · obtain ⟨x,a,ha⟩ := steep f hf
    have inj : Tendsto (fun j => (j.1.2,j.2)) l (atTop ×ˢ 𝓝 k) :=
      (tendsto_snd.comp tendsto_fst).prodMk tendsto_snd
    have he := (escapes f x a h).comp inj
    have ht := he.atTop_add (((g p).add e).neg)
    exact (ht.eventually (eventually_gt_atTop (-r))).mono fun j hj => by
      dsimp at hj
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := Book.profile (A j.1.1 j.1.2) j.2
       let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       let q4 := Pair.profile (Fence.line f x a j.1.2) j.2
       let q5 := Cash.Proof.pre (slack j.1.1) 1 Cash.Proof.eps
       have q6 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (slack j.1.1)) q6
       let q8 := Cash.Proof.pre q4 1 Cash.Proof.eps
       let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
       let q10 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
       have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q4) q7 (@Cash.Proof.aj ℝ q3 q9 q10)
       have q12 := @Cash.Proof.cLeaf ℝ q3 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q13 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q14 := @Cash.Proof.both ℝ _ q9 q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) Cash.Proof.z Cash.Proof.z Cash.Proof.z q12 q13 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
       let q15 := Cash.Proof.pre q2 1 Cash.Proof.eps
       have q16 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) (Cash.Proof.leaf ⟨1, 0, 0⟩ q5))
       have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) (@Cash.Proof.normNeg _ q3 _ _ _ q11 q14) q16
       have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 (ha j.1.1 j.1.2 j.2)
       have q19 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 r) q19
       have q21 := @Cash.Proof.cLeaf ℝ q3 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q22 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
       have q23 := @Cash.Proof.normNeg ℝ _ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) q22 (@Cash.Proof.normAtom ℝ q3 q2) q21
       let q24 := Cash.Proof.pre (Pair.profile p j.2) 1 Cash.Proof.eps
       let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
       have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Pair.profile p j.2)) q23 (@Cash.Proof.ajs ℝ q3 q25 q22)
       have q27 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q22 q25) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps))
       have q29 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Pair.profile p j.2)) (@Cash.Proof.normAtom ℝ q3 (slack j.1.1)) (@Cash.Proof.aj ℝ _ q25 _)
       have q30 := @Cash.Proof.cLeaf ℝ q3 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q31 := Cash.Proof.both _ _ _ _ _ _ _ q30 q6 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
       have q32 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q24) (Cash.Proof.node q9 q10)
       have q33 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q9 q10) q32
       have q34 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q4) (Cash.Proof.normNeg _ _ _ q29 q31) q33
       have q35 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q36 := Cash.Proof.normSub _ _ _ _ _ q34 (Cash.Proof.normNeg _ _ _ q20 q35) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
       have q37 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q36 hj
       have q40 := fun (q1 : ¬Pair.profile p j.2 - q2 < r) => have q28 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q26 q20 q27) (@Cash.Proof.negLT ℝ _ _ r q1) :);
         have q38 := (Cash.Proof.hadd _ _ _ _ _ q28 q37 (@Cash.Proof.both ℝ _ _ _ _ _ q22 _ _ (@Cash.Proof.left1 ℝ _ q22 q25 _ _ q22 q30 (@Cash.Proof.azr ℝ _ q22)) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q35 (@Cash.Proof.azl ℝ _ _))
         (@Cash.Proof.aj ℝ _ q22 _)) :); have q39 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q18 q38 (@Cash.Proof.both ℝ _ _ _ q22 _ _ _ _ q21 (@Cash.Proof.both ℝ _ _ _ q9 q10 _ _ _ (@Cash.Proof.cLeaf ℝ _ q8 _ _ rfl) q6
         (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q39 :)
       exact Classical.byContradiction q40)

lemma witness_limit {g : F.M → ℝ} (hg : Integrable g (Λ F.M)) (g0 : ∀ k, 0 ≤ g k)
    (w : Witness s t p 0 0)
    (point : ∀ᵐ k ∂Λ F.M, ∀ r > g k, Witness s t p k r)
    {A : ℕ → ℕ → Book F.M}
    (fixed : ∀ q ∈ t, ∀ m n k, q.profile k - 2*slack m ≤ (A m n).profile k)
    (steep : ∀ f ∈ s, ∃ x a, ∀ m n k,
      (f.line x a n).profile k - slack m ≤ (A m n).profile k)
    (same : ∃ q ∈ t, q.site = p.site)
    {b} (hb : (∫ k, g k ∂Λ F.M) < b) :
    ∃ m, ∀ᶠ n in atTop,
      p.score < (A m n).row.score ∧ tapBill F (A m n) p ≤ b := by
  let f (i : ℕ × ℕ) k := p.profile k - (A i.1 i.2).profile k
  have zero := w.eventually fixed steep
  have at_fixed (k : F.M) : Tendsto (fun i => (i,k)) Limits (Limits ×ˢ 𝓝 k) :=
    tendsto_id.prodMk tendsto_const_nhds
  have price : ∀ᶠ i in Limits, tapBill F (A i.1 i.2) p ≤ b := by
    obtain ⟨q,hq,h⟩ := same
    refine upper_integral (f := f) hg g0 (fun i => (pair_cont p).sub (book_cont _))
      (C := p.score - q.score + 2) ?_ (zero.mono fun _ h => h.le) ?_ hb

    · refine Eventually.of_forall fun i k => ?_
      have e := fixed q hq i.1 i.2 k
      simp only [f,Pair.profile,h,slack] at e ⊢
      (set_option backward.isDefEq.respectTransparency false in
       let qq2 := Book.profile (A i.1 i.2) k
       have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let qq4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       have qq5 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
         (@Cash.Rules.natNonneg ℝ qq4 i.1)
       let qq6 : ℝ := Nat.cast i.1
       let qq7 := qq6 + 1
       let qq8 := qq7⁻¹
       let qq9 := Cash.Proof.pre qq8 1 Cash.Proof.eps
       have qq10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq9) (@Eq.refl Bool true)
       have qq11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ qq4) (@Cash.Proof.normAtom ℝ qq4 qq8) qq10
       have qq12 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq9) rfl
       let qq13 := 1 / qq7
       let qq14 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq9
       let qq15 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq9
       have qq16 := @Cash.Proof.normMul ℝ _ 2 qq13 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) qq14 qq15 (@Cash.Proof.normNat ℝ qq4 2) (Eq.trans (@Cash.Rules.div_rule ℝ qq4 1 qq7) qq11) qq12
       have qq17 := @Cash.Proof.cLeaf ℝ qq4 qq9 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       let qq18 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq9
       have qq19 := @Cash.Proof.normNeg ℝ _ (2 * qq13) qq15 qq18 qq16 qq17
       have qq20 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 q.score) (@Cash.Proof.normAtom ℝ qq4 (⟪p.site, k⟫)) (@Cash.Proof.ajs ℝ _ _ _)
       let qq21 := Cash.Proof.pre q.score 1 Cash.Proof.eps
       let qq22 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq21
       let qq23 := Cash.Proof.pre ⟪p.site, k⟫ 1 Cash.Proof.eps
       let qq24 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq23
       have qq25 := @Cash.Proof.aj ℝ qq4 qq24 (Cash.Proof.node qq18 qq22)
       have qq26 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq4 qq22 qq18) qq25
       have qq27 := @Cash.Proof.cLeaf ℝ qq4 qq23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq28 := @Cash.Proof.cLeaf ℝ qq4 qq9 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have qq29 := @Cash.Proof.cLeaf ℝ qq4 qq21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let qq30 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq21
       have qq31 := @Cash.Proof.both ℝ _ qq18 qq22 qq15 qq30 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq28 qq29 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
       have qq32 := @Cash.Proof.both ℝ _ qq24 (Cash.Proof.node qq18 qq22) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq23) (Cash.Proof.node qq15 qq30) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq27 qq31 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
       have qq33 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq20 qq19 qq26) qq32
       have qq34 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) qq33 (@Cash.Proof.ajs ℝ _ _ _)
       have qq35 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq34 e
       have qq36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq23) rfl
       have qq37 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq9) (@Eq.refl Bool true)
       have qq38 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq21) rfl
       let qq39 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq21
       let qq40 := Cash.Proof.node qq14 qq39
       have qq41 := @Cash.Proof.mulL ℝ _ qq15 qq30 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) qq14 qq39 qq40 qq37 qq38 (@Cash.Proof.aj ℝ qq4 qq14 qq39)
       let qq42 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq23
       have qq43 := Cash.Proof.mulL _ _ _ _ _ _ qq36 qq41 (@Cash.Proof.aj ℝ qq4 qq42 qq40)
       let qq44 := Cash.Proof.pre qq2 1 Cash.Proof.eps
       have qq45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq44) (@Eq.refl Bool true)
       have qq46 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.node qq42 qq40) (Cash.Proof.leaf ⟨1, 0, 1⟩ qq44)
       have qq47 := Cash.Proof.hmul _ _ _ _ _ qq35 (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq43 qq45 qq46)
       have qq48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 q.score) qq29
       let qq49 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.score 1 Cash.Proof.eps)
       have qq50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 p.score) qq48 (@Cash.Proof.ajs ℝ qq4 qq49 qq30)
       have qq51 := @Cash.Proof.ajs ℝ qq4 qq30 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
       have qq52 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) qq30) qq49
       have qq53 := Cash.Proof.normAdd _ _ _ _ _ qq50 (@Cash.Proof.normNat ℝ qq4 2) (Cash.Proof.left0 _ _ _ _ _ qq51 qq52)
       have qq54 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have qq55 := @Cash.Proof.cLeaf ℝ qq4 qq21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have qq56 := Cash.Proof.both _ _ _ _ _ _ _ qq54 qq55 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
       have qq57 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre p.score 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq58 := Cash.Proof.both _ _ _ _ _ _ _ qq56 qq57 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
       have qq59 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 p.score) (@Cash.Proof.normAtom ℝ qq4 (⟪p.site, k⟫)) (@Cash.Proof.ajs ℝ qq4 qq49 qq24)
       have qq60 := @Cash.Proof.cLeaf ℝ qq4 qq44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let qq61 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq44
       have qq62 := @Cash.Proof.normNeg ℝ _ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq44) qq61 (@Cash.Proof.normAtom ℝ qq4 qq2) qq60
       have qq63 := @Cash.Proof.aj ℝ qq4 qq24 (Cash.Proof.node qq49 qq61)
       have qq64 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq4 qq49 qq61) qq63
       have qq65 := @Cash.Proof.left0 ℝ _ qq49 qq61 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre p.score 1 Cash.Proof.eps)) Cash.Proof.z qq61 qq57 (@Cash.Proof.azl ℝ qq4 qq61)
       have qq66 := @Cash.Proof.ajs ℝ qq4 qq24 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
       let qq67 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) qq24
       have qq68 := Cash.Proof.right0 _ _ _ _ _ qq66 (@Cash.Proof.aj ℝ qq4 qq67 qq22)
       have qq69 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.node qq67 qq22) qq61
       have qq70 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq59 qq62 qq64) (Cash.Proof.normNeg _ _ _ qq53 qq58) (Cash.Proof.both _ _ _ _ _ _ _ qq68 qq65 qq69)
       have qq72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq21) rfl
       have qq73 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
       have qq74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq23) rfl
       have qq75 := Cash.Proof.mulL _ _ _ _ _ _ qq73 qq74 (@Cash.Proof.aj ℝ _ _ _)
       let qq76 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ qq23)
       let qq77 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq21
       have qq78 := Cash.Proof.mulL _ _ _ _ _ _ qq75 qq72 (@Cash.Proof.aj ℝ qq4 qq76 qq77)
       have qq79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq44) rfl
       have qq80 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.node qq76 qq77) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq44)
       have qq82 := @Cash.Proof.cLeaf ℝ qq4 qq44 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
       have qq83 := @Cash.Proof.cLeaf ℝ qq4 qq21 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
       have qq84 := @Cash.Proof.left1 ℝ _ qq14 qq39 qq77 Cash.Proof.z qq14 qq83 (@Cash.Proof.azr ℝ qq4 qq14)
       have qq85 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq14
       have qq86 := @Cash.Proof.cLeaf ℝ qq4 qq23 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
       have qq87 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
       have qq88 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq86 qq87) qq84 qq85
       have qq89 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq14)
       have qq91 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq92 := Cash.Proof.right0 _ _ _ _ _ qq91 (@Cash.Proof.azl ℝ qq4 qq14)
       have qq94 := Cash.Proof.preL qq6 _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq9)
       have qq95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq94 (@Eq.refl Bool true)
       have qq98 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq6) (@Cash.Proof.normOne ℝ qq4) (@Cash.Proof.ajs ℝ _ _ _)
       have qq99 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre qq6 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq100 := Cash.Proof.both _ _ _ _ _ _ _ qq91 qq99 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
       let qq101 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq6 1 Cash.Proof.eps))
       have qq102 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq4) (Cash.Proof.normNeg _ _ _ qq98 qq100) (@Cash.Proof.azl ℝ qq4 qq101)
       have qq104 := fun (qq97 : qq7 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq102 qq97
       have qq106 := Cash.Proof.normMul _ _ _ _ _ qq98 (@Cash.Proof.normAtom ℝ qq4 qq8) (@Cash.Proof.mulL ℝ _ _ _ qq14 qq14 _ _ qq10 qq95 (@Cash.Proof.aj ℝ _ qq14 _))
       have qq107 := @Cash.Proof.cLeaf ℝ qq4 qq9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq108 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre qq6 1 qq9) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq109 := Cash.Proof.both _ _ _ _ _ _ _ qq107 qq108 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
       have qq110 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq4) (Cash.Proof.normNeg _ _ _ qq106 qq109) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
       have qq112 := fun (qq105 : qq7 * qq8 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq110 qq105
       have qq113 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq4 qq7))
       have qq117 := fun (qq115 : qq8 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ qq8 _ _ _ (@Cash.Proof.normZero ℝ qq4) (@Cash.Proof.normNeg ℝ _ qq8 qq14 _ (@Cash.Proof.normAtom ℝ qq4 qq8) qq107)
         (@Cash.Proof.azl ℝ _ _)) qq115
       have qq120 := fun (qq118 : 0 < qq7) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ qq7 _ _ _ _ qq98 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ qq4) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z))
         (@Cash.Proof.azr ℝ _ _)) qq118
       have qq121 := And.left (And.right (@Cash.Rules.inv_rule ℝ qq4 qq7))
       have qq130 := fun (qq1 : ¬p.score + ⟪p.site, k⟫ - qq2 ≤ p.score - q.score + 2) => have qq71 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq70 (@Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq81 := (Cash.Proof.hmul _ _ _ _ _ qq71
         (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq78 qq79 qq80) :); have qq90 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq47 qq81 (Cash.Proof.both _ _ _ _ _ _ _ qq88 qq82 qq89) :);
         have qq93 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 0⟩) rfl) qq90 qq92 :); have qq96 := (Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ qq5 qq93 qq95 :); have qq124 := (fun
         (qq122 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ qq9)) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ _ qq14 _ qq122 qq93 (@Cash.Proof.cLeaf ℝ _ qq9 _ _ (@Eq.refl Bool true))) :); have qq126 := (fun
         (qq114 : Cash.Proof.Holds Cash.Proof.Kind.eq qq101) => have qq125 := (Cash.Proof.hadd _ _ _ _ _ qq114 (Or.resolve_left (Or.imp qq117 qq120 qq121) qq124) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
         (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) :); (Cash.Proof.hfalse qq125 :) :); have qq127 := (Or.resolve_left (Or.imp qq104 qq112 (And.right
         (And.right qq113))) qq126 :); have qq128 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq90 qq127 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ qq14 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) qq107
         (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ _)) :); have qq129 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq96 qq128 qq108 :); (Cash.Proof.hfalse qq129 :)
       exact Classical.byContradiction qq130)
    · exact point.mono fun k hk r hr => by
        have := (at_fixed k).eventually ((hk _ hr).eventually fixed steep)
        exact this
  have low := (at_fixed 0).eventually zero
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := eventually_prod_iff.mp (price.and low)
  obtain ⟨m,hm⟩ := h₂.exists
  refine ⟨m, h₄.mono fun n hn => ?_⟩
  obtain ⟨pr,lo⟩ := h₅ hm hn
  refine ⟨lt_of_lt_of_le (b := (A m n).profile 0) ?_ ?_, pr⟩
  · have : p.profile 0 < (A m n).profile 0 := sub_neg.mp lo
    rwa [Pair.profile,inner_zero_right,add_zero] at this
  · unfold Book.profile
    exact Finset.sup'_le _ _ fun _ h => by rw [Pair.profile,inner_zero_right,add_zero]; exact score_le h


namespace World

variable {K α : Type} [Field K] [Finite α] [Nonempty α] {v : K →+* L} {W : World S v α}
    {z : Sig S L α}

/-- Weak fixed tap. -/
def Weak (W : World S v α) (z : Sig S L α) (x : S.Site) (a : ℝ) :=
  ∀ b < a, W.Tap z (rod x b)

lemma Tap.weak {x a} (h : W.Tap z (rod x a)) : W.Weak z x a :=
  fun _ hb => h.lower hb.le

lemma Eval.weak {x} (h : W.Eval x z) {a}
    (g : ‖W.val x z‖ ≤ exp (-a)) : W.Weak z (S.core x) a :=
  fun _ hb => h.tap (g.trans_lt (Real.exp_lt_exp.mpr (neg_lt_neg hb)))

lemma Guard.collect (h : W.Guard z s) :
    ∃ T : Lines F, W.Tapped F z T ∧ ∀ f ∈ s, ∃ x a, f.line x a ∈ T := by
  choose x a hx using h
  refine ⟨s.attach.image (fun f => f.val.line (x _ f.property) (a _ f.property)), ?_, ?_⟩
  · intro p hp; obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hp
    exact hx _ _
  · intro f hf; exact ⟨_,_, Finset.mem_image_of_mem _ (s.mem_attach ⟨f,hf⟩)⟩

lemma Guard.buy (h : W.Guard z s)
    (tap : ∀ q ∈ t, W.Weak z (F.site q.site) q.score)
    (same : ∃ q ∈ t, q.site = p.site)
    {g : F.M → ℝ} (hg : Integrable g (Λ F.M)) (g0 : ∀ k, 0 ≤ g k)
    (w : Witness s t p 0 0)
    (point : ∀ᵐ k ∂Λ F.M, ∀ r > g k, Witness s t p k r) :
    W.Can (∫ k, g k ∂Λ F.M) (Lit z (plot F (flat p))) := by
  obtain ⟨T,hT,steep⟩ := h.collect
  let test (m) (q : Pair F.M) := flat (bump (-slack m) q)
  let V m := T ∪ t.image (test m)
  have vt {q} (hq : q ∈ t) m : test m q ∈ V m :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)
  have tapped m : W.Tapped F z (V m) := by
    refine tapped_union.mpr ⟨hT,?_⟩
    intro p hp; obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact tap q hq (q.score + -slack m) (by (set_option backward.isDefEq.respectTransparency false in
                                             let qq2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                             have qq3 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre q.score 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have qq4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 q.score) qq3
                                             have qq5 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (slack m) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have qq6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 (slack m)) qq5
                                             have qq7 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q.score 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (slack m) 1 Cash.Proof.eps))
                                             have qq8 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 q.score) qq6 qq7
                                             have qq9 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (slack m) 1 Cash.Proof.eps))
                                             have qq10 := Cash.Proof.normSub _ _ _ _ _ qq8 qq4 (Cash.Proof.left1 _ _ _ _ _ qq3 qq9)
                                             have qq12 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (slack m)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                               (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (slack_pos m)
                                             have qq13 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (slack m) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have qq15 := fun (qq1 : ¬q.score + -slack m < q.score) => have qq11 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq10 (Cash.Proof.negLT _ _ _ qq1) :);
                                               (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq11 qq12 qq13) :)
                                             exact Classical.byContradiction qq15))
  obtain ⟨o,ho,eq⟩ := same
  have ne m n : (level (V m) n).Nonempty := ⟨_,to_level (vt ho m) n⟩
  choose A hA using fun m n => round_book (ne m n) (neg_neg_of_pos (slack_pos m))

  refine can_close fun b hb => ?_
  obtain ⟨m,hm⟩ := witness_limit hg g0 w point (A := A) (by
      intro q hq m n k
      have e := (hA m n).below (to_level (vt hq m) n) k
      simp only [test,flat,bump_profile] at e
      (set_option backward.isDefEq.respectTransparency false in
       have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let qq3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       have qq4 := @Cash.Proof.normAtom ℝ qq3 (Book.profile (A m n) k)
       have qq5 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (slack m) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 (slack m)) qq5
       have qq7 := @Cash.Proof.ajs ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Pair.profile q k) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (slack m) 1 Cash.Proof.eps))
       have qq8 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Pair.profile q k)) qq6 qq7
       have qq9 := @Cash.Proof.aLeaf ℝ qq3 (Cash.Proof.pre (slack m) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
       have qq10 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (slack m) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Pair.profile q k) 1 Cash.Proof.eps))
       have qq11 := Cash.Proof.normAdd _ _ _ _ _ qq8 qq6 (Cash.Proof.left0 _ _ _ _ _ qq9 qq10)
       have qq12 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (slack m) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have qq13 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Pair.profile q k) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq14 := Cash.Proof.both _ _ _ _ _ _ _ qq12 qq13 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
       have qq15 := Cash.Proof.normSub _ _ _ _ _ qq4 (Cash.Proof.normNeg _ _ _ qq11 qq14) (@Cash.Proof.ajs ℝ _ _ _)
       have qq16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq15 e
       have qq17 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (slack m) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have qq18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.normAtom ℝ qq3 (slack m)) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl)) qq17
       have qq19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Pair.profile q k)) qq18 (@Cash.Proof.ajs ℝ _ _ _)
       have qq20 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Book.profile (A m n) k) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq21 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (slack m) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Pair.profile q k) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩
         (Cash.Proof.pre (Book.profile (A m n) k) 1 Cash.Proof.eps))
       have qq22 := Cash.Proof.normSub _ _ _ _ _ qq19 (Cash.Proof.normNeg _ _ _ qq4 qq20) qq21
       have qq25 := fun (qq1 : ¬Pair.profile q k - 2 * slack m ≤ Book.profile (A m n) k) => have qq23 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq22 (@Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq24 := (Cash.Proof.hadd _ _ _ _ _ qq16 qq23
         (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ qq17 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) qq20 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) :); (Cash.Proof.hfalse qq24 :)
       exact Classical.byContradiction qq25))
    (fun f hf => by
      obtain ⟨x,a,ha⟩ := steep f hf
      refine ⟨x,a,fun m n k => ?_⟩
      rw [sub_eq_add_neg]
      exact (hA m n).below (to_level (Finset.mem_union_left _ ha) n) k)
    ⟨o,ho,eq⟩ hb
  refine (tapped m).buy (A m) _ ?_ (fun _ he => hm.mono fun _ hn =>
    hn.2.trans (le_add_of_nonneg_right he.le))
  filter_upwards [hm] with n hn
  refine ⟨⟨?_,hn.1⟩,fun _ => (hA m n).under⟩
  rw [(hA m n).sites]
  exact ⟨_,to_level (vt ho m) n,eq⟩

variable {x : ℝ}

/-- **DCT improvement rule.** Cost for tapping a destination,
using fences and two weak fixed taps. -/
lemma Guard.improve (h : W.Guard z s) (hx : W.Eval x z)
    {u v' : F.M} {a b : ℝ} (hu : W.Weak z (F.site u) a) (hv : W.Weak z (F.site v') b)
    (d : ℝ) (low : Away s ∨ d < a)
    (g : F.M → ℝ) (hg : Integrable g (Λ F.M)) (g0 : ∀ k, 0 ≤ g k)
    (ex : ∀ k ∈ region s, d+x*k.fst ≤ g k + max (a+⟪u,k⟫) (b+⟪v',k⟫)) :
    W.Can (∫ k, g k ∂Λ F.M) (Lit z (rod (S.core x) d)) := by
  obtain ⟨c,hc⟩ := hx
  rw [← site_core F x] at hc ⊢
  refine h.buy (p := ⟨_,d⟩)
    (t := {⟨u,a⟩,⟨v',b⟩,⟨x • F.H,c⟩}) ?_ ⟨⟨x • F.H,c⟩,by simp,rfl⟩ hg g0 ?_ ?_
  · simpa [hu,hv] using hc.weak
  · rcases low with ⟨f,hf,hb⟩|hb
    · exact .inr ⟨f,hf,by simpa using hb⟩
    · exact .inl ⟨⟨u,a⟩,by simp,by simpa only [Pair.profile,inner_zero_right,add_zero,sub_zero]⟩

  · filter_upwards [clean s] with k clean r hr
    by_cases hk : k ∈ region s
    · have := ex k hk
      left
      rcases le_total (a+⟪u,k⟫) (b+⟪v',k⟫) with g|g
      · exact ⟨⟨v',b⟩,by simp, by
          simp only [Pair.profile,real_inner_smul_left,Frame.inner_H]
          (set_option backward.isDefEq.respectTransparency false in
           rename_i qi1
           let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
           have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
           let q5 := a + ⟪u, k⟫
           let q6 := b + ⟪v', k⟫
           let q7 := max q5 q6
           have q8 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 a) (@Cash.Proof.normAtom ℝ q3 (⟪u, k⟫)) (@Cash.Proof.ajs ℝ _ _ _)
           let q9 := max q5 q6
           let q10 := Cash.Proof.pre q9 1 Cash.Proof.eps
           have q11 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q9) q11
           let q13 := Cash.Proof.pre ⟪u, k⟫ 1 Cash.Proof.eps
           let q14 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
           let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
           have q16 := Cash.Proof.normSub _ _ _ _ _ q8 q12 (@Cash.Proof.ajs ℝ q3 q14 q15)
           have q18 := fun (q2 : q7 = q5) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q16 q2
           have q21 := fun (q19 : q7 = q6) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ q6 q9 _ q15 _ (@Cash.Proof.normAdd ℝ _ b _ _ _ _ (@Cash.Proof.normAtom ℝ _ b) (@Cash.Proof.normAtom ℝ _ _)
             (@Cash.Proof.ajs ℝ _ _ _)) q12 (@Cash.Proof.left0 ℝ _ _ _ q15 _ _ (@Cash.Proof.ajs ℝ _ _ q15) (@Cash.Proof.aj ℝ _ _ _))) q19
           have q22 := And.right (And.right (@Cash.Rules.max_rule ℝ q3 q5 q6))
           have q24 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (WithLp.fst k) 1 Cash.Proof.eps)
           have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL x _ _ _ 1 q24) rfl
           have q26 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 x) (@Cash.Proof.normAtom ℝ q3 (WithLp.fst k)) q25
           have q27 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 d) q26 (@Cash.Proof.aj ℝ _ _ _)
           let q28 := Cash.Proof.pre d 1 Cash.Proof.eps
           have q29 := @Cash.Proof.cLeaf ℝ q3 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           let q30 := Cash.Proof.pre x 1 (Cash.Proof.pre (WithLp.fst k) 1 Cash.Proof.eps)
           have q31 := @Cash.Proof.cLeaf ℝ q3 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q32 := Cash.Proof.both _ _ _ _ _ _ _ q29 q31 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
           have q33 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (qi1 k)) (@Cash.Proof.normAtom ℝ q3 q9) (@Cash.Proof.ajs ℝ _ _ _)
           let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
           let q35 := Cash.Proof.leaf ⟨0, 1, 0⟩ q30
           let q36 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
           let q37 := Cash.Proof.node q34 q35
           have q38 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q34 q35) (@Cash.Proof.aj ℝ q3 q36 q37)
           let q39 := Cash.Proof.node q36 q37
           let q40 := Cash.Proof.pre (qi1 k) 1 Cash.Proof.eps
           have q41 := @Cash.Proof.aj ℝ q3 q39 (Cash.Proof.leaf ⟨1, 0, 0⟩ q40)
           have q42 := Cash.Proof.normSub _ _ _ _ _ q33 (Cash.Proof.normNeg _ _ _ q27 q32) (Cash.Proof.left0 _ _ _ _ _ q38 q41)
           have q43 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q42 this
           have q44 := @Cash.Proof.cLeaf ℝ q3 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q45 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (qi1 k)) q44
           let q46 := Cash.Proof.leaf ⟨0, 1, 0⟩ q40
           have q47 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps)) q46
           have q48 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r) q45 q47
           have q49 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q48 hr
           have q51 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 b) (@Cash.Proof.normAtom ℝ q3 (⟪v', k⟫)) (@Cash.Proof.ajs ℝ _ _ _)
           have q52 := @Cash.Proof.cLeaf ℝ q3 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q53 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q54 := Cash.Proof.both _ _ _ _ _ _ _ q52 q53 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
           let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)
           let q56 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)
           let q57 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
           let q58 := Cash.Proof.node q56 q55
           have q59 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q55 q56) (@Cash.Proof.aj ℝ q3 q57 q58)
           let q60 := Cash.Proof.pre ⟪v', k⟫ 1 Cash.Proof.eps
           let q61 := Cash.Proof.leaf ⟨1, 0, 0⟩ q60
           have q62 := @Cash.Proof.aj ℝ q3 q61 (Cash.Proof.node q57 q58)
           have q63 := Cash.Proof.normSub _ _ _ _ _ q51 (Cash.Proof.normNeg _ _ _ q8 q54) (Cash.Proof.left1 _ _ _ _ _ q59 q62)
           have q64 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q63 g
           let q65 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
           let q66 := Cash.Proof.leaf ⟨0, 1, 0⟩ q60
           let q67 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps)
           let q68 := Cash.Proof.node q66 q65
           have q69 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q65 q66) (@Cash.Proof.aj ℝ q3 q67 q68)
           let q70 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
           let q71 := Cash.Proof.node q67 q68
           have q72 := Cash.Proof.left1 _ _ _ _ _ q69 (@Cash.Proof.aj ℝ q3 q70 q71)
           have q73 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q70 q71) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
           have q74 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ r _ _ _ q27 (@Cash.Proof.normNeg ℝ _ r _ _ (@Cash.Proof.normAtom ℝ q3 r) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.left1 ℝ _ _ _ _ _ _
             (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))) (@Cash.Proof.normNeg ℝ _ _ _ _ q51 (@Cash.Proof.both ℝ _ q61 q55 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q60 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
             (@Cash.Proof.azl ℝ q3 Cash.Proof.z))) (Cash.Proof.right0 _ _ _ _ _ q72 q73)
           have q76 := @Cash.Proof.cLeaf ℝ q3 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q77 := @Cash.Proof.right0 ℝ _ q66 q65 q61 Cash.Proof.z q65 q76 (@Cash.Proof.azl ℝ q3 q65)
           let q78 := Cash.Proof.node q67 q65
           have q79 := @Cash.Proof.right1 ℝ _ q67 q68 q61 q65 q78 q77 (@Cash.Proof.aj ℝ q3 q67 q65)
           have q80 := Cash.Proof.right1 _ _ _ _ _ q79 (@Cash.Proof.aj ℝ q3 q70 q78)
           have q81 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q82 := Cash.Proof.left1 _ _ _ _ _ q81 (@Cash.Proof.azr ℝ q3 q56)
           let q83 := Cash.Proof.node q57 q56
           have q84 := @Cash.Proof.left1 ℝ _ q57 q58 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) q56 q83 q82 (@Cash.Proof.aj ℝ q3 q57 q56)
           have q85 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q70 q78) q83
           have q87 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q88 := Cash.Proof.left1 _ _ _ _ _ q87 (@Cash.Proof.azr ℝ q3 q15)
           let q89 := Cash.Proof.node q15 q65
           have q90 := @Cash.Proof.right0 ℝ _ q67 q65 (Cash.Proof.node q15 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps))) q15 q89 q88 (@Cash.Proof.aj ℝ q3 q15 q65)
           have q91 := Cash.Proof.right1 _ _ _ _ _ q90 (@Cash.Proof.aj ℝ q3 q70 q89)
           have q92 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ q46 q57 _ q46 q52 (@Cash.Proof.azl ℝ _ q46)) q53 (@Cash.Proof.azr ℝ q3 q46)
           let q93 := Cash.Proof.node q70 q89
           have q94 := Cash.Proof.both _ _ _ _ _ _ _ q91 q92 (@Cash.Proof.aj ℝ q3 q93 q46)
           have q96 := @Cash.Proof.cLeaf ℝ q3 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q97 := @Cash.Proof.cLeaf ℝ q3 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q98 := Cash.Proof.both _ _ _ _ _ _ _ q11 q97 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
           have q99 := @Cash.Proof.both ℝ _ q36 q37 q70 q89 Cash.Proof.z Cash.Proof.z Cash.Proof.z q96 q98 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
           have q100 := @Cash.Proof.both ℝ _ q39 (Cash.Proof.leaf ⟨1, 0, 0⟩ q40) q93 q46 Cash.Proof.z Cash.Proof.z Cash.Proof.z q99 q44 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
           have q108 := fun (q1 : ¬d + x * WithLp.fst k - r < b + ⟪v', k⟫) => have q75 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q74 (Cash.Proof.negLT _ _ _ q1) :); have q86 := (Cash.Proof.hadd _ _ _ _ _ q64 q75
             (Cash.Proof.both _ _ _ _ _ _ _ q80 q84 q85) :); have q102 := (fun (q23 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q15 q14)) => have q50 := (Cash.Proof.hadd _ _ _ _ _ q23 q49 (@Cash.Proof.both ℝ _ q15 q14 _ q46 _ _ _
             (@Cash.Proof.aj ℝ _ q15 _) (@Cash.Proof.left0 ℝ _ _ _ q46 _ _ (@Cash.Proof.aj ℝ _ _ q46) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
             have q95 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q50 q86 q94 :); have q101 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q43 q95 q100 :); (Cash.Proof.hfalse q101 :) :); have q107 := (fun
             (q103 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.node q15 q61) q55)) => have q104 := (Cash.Proof.hadd _ _ _ _ _ q103 q49 (@Cash.Proof.both ℝ _ _ q55 _ q46 _ _ _ (@Cash.Proof.left0 ℝ _ q15 q61 _ _ _
             (@Cash.Proof.aj ℝ _ q15 _) (@Cash.Proof.aj ℝ _ _ q61)) (@Cash.Proof.ajs ℝ _ q55 q46) (@Cash.Proof.aj ℝ _ _ _)) :); have q105 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q104 q75 (@Cash.Proof.both ℝ _ _ _ _ _ q93 q46 _
             (@Cash.Proof.right1 ℝ _ q70 q71 _ q89 q93 (@Cash.Proof.both ℝ _ _ q61 q67 q68 q15 q65 q89 q88 q77 (@Cash.Proof.aj ℝ q3 q15 q65)) (@Cash.Proof.aj ℝ q3 q70 q89)) (@Cash.Proof.left1 ℝ _ q46 q55 _ _ q46 q81
             (@Cash.Proof.azr ℝ q3 q46)) (@Cash.Proof.aj ℝ q3 q93 q46)) :); have q106 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q43 q105 q100 :); (Cash.Proof.hfalse q106 :) :); (Or.elim (Or.imp q18 q21 q22) q102 q107 :)
           exact Classical.byContradiction q108)⟩
      · exact ⟨⟨u,a⟩,by simp, by
          simp only [Pair.profile,real_inner_smul_left,Frame.inner_H]
          (set_option backward.isDefEq.respectTransparency false in
           rename_i qi1
           let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
           have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
           let q5 := a + ⟪u, k⟫
           let q6 := b + ⟪v', k⟫
           let q7 := max q5 q6
           have q8 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 a) (@Cash.Proof.normAtom ℝ q3 (⟪u, k⟫)) (@Cash.Proof.ajs ℝ _ _ _)
           let q9 := max q5 q6
           let q10 := Cash.Proof.pre q9 1 Cash.Proof.eps
           have q11 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q9) q11
           let q13 := Cash.Proof.pre ⟪u, k⟫ 1 Cash.Proof.eps
           let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
           let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
           let q16 := Cash.Proof.node q15 q14
           let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)
           have q18 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q14 q15) (@Cash.Proof.aj ℝ q3 q16 q17)
           have q20 := fun (q2 : q7 = q5) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q8 q12 q18) q2
           have q23 := fun (q21 : q7 = q6) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ q6 q9 _ q15 _ (@Cash.Proof.normAdd ℝ _ b _ _ _ _ (@Cash.Proof.normAtom ℝ _ b) (@Cash.Proof.normAtom ℝ _ _)
             (@Cash.Proof.ajs ℝ _ _ _)) q12 (@Cash.Proof.ajs ℝ _ _ q15)) q21
           have q24 := And.right (And.right (@Cash.Rules.max_rule ℝ q3 q5 q6))
           have q26 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (WithLp.fst k) 1 Cash.Proof.eps)
           have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL x _ _ _ 1 q26) rfl
           have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 x) (@Cash.Proof.normAtom ℝ q3 (WithLp.fst k)) q27
           have q29 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 d) q28 (@Cash.Proof.aj ℝ _ _ _)
           let q30 := Cash.Proof.pre d 1 Cash.Proof.eps
           have q31 := @Cash.Proof.cLeaf ℝ q3 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           let q32 := Cash.Proof.pre x 1 (Cash.Proof.pre (WithLp.fst k) 1 Cash.Proof.eps)
           have q33 := @Cash.Proof.cLeaf ℝ q3 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q34 := Cash.Proof.both _ _ _ _ _ _ _ q31 q33 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
           have q35 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (qi1 k)) (@Cash.Proof.normAtom ℝ q3 q9) (@Cash.Proof.ajs ℝ _ _ _)
           let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
           let q37 := Cash.Proof.leaf ⟨0, 1, 0⟩ q32
           let q38 := Cash.Proof.node q36 q37
           have q39 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q30) q38
           have q40 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q36 q37) q39
           let q41 := Cash.Proof.pre (qi1 k) 1 Cash.Proof.eps
           have q42 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q30) q38) (Cash.Proof.leaf ⟨1, 0, 0⟩ q41)
           have q43 := Cash.Proof.normSub _ _ _ _ _ q35 (Cash.Proof.normNeg _ _ _ q29 q34) (Cash.Proof.left0 _ _ _ _ _ q40 q42)
           have q44 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q43 this
           have q45 := @Cash.Proof.cLeaf ℝ q3 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q46 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (qi1 k)) q45
           have q47 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q41)
           have q48 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r) q46 q47
           have q49 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q48 hr
           let q51 := Cash.Proof.leaf ⟨1, 0, 0⟩ q32
           let q52 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
           let q53 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps)
           let q54 := Cash.Proof.node q52 q51
           have q55 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q51 q52) (@Cash.Proof.aj ℝ q3 q53 q54)
           let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
           let q57 := Cash.Proof.node q53 q54
           have q58 := Cash.Proof.left1 _ _ _ _ _ q55 (@Cash.Proof.aj ℝ q3 q56 q57)
           have q59 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q56 q57) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
           have q60 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ r _ _ _ q29 (@Cash.Proof.normNeg ℝ _ r _ _ (@Cash.Proof.normAtom ℝ q3 r) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.left1 ℝ _ _ _ _ _ _
             (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))) (@Cash.Proof.normNeg ℝ _ _ _ _ q8 (@Cash.Proof.both ℝ _ q14 q17 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q13 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
             (@Cash.Proof.azl ℝ q3 Cash.Proof.z))) (Cash.Proof.right0 _ _ _ _ _ q58 q59)
           have q62 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q63 := Cash.Proof.left1 _ _ _ _ _ q62 (@Cash.Proof.azr ℝ q3 q15)
           have q64 := @Cash.Proof.cLeaf ℝ q3 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q65 := @Cash.Proof.right0 ℝ _ q52 q51 q14 Cash.Proof.z q51 q64 (@Cash.Proof.azl ℝ q3 q51)
           have q66 := @Cash.Proof.both ℝ _ (Cash.Proof.node q15 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps))) q14 q53 q54 q15 q51 (Cash.Proof.node q15 q51) q63 q65 (@Cash.Proof.aj ℝ q3 q15 q51)
           have q67 := @Cash.Proof.aj ℝ q3 q56 (Cash.Proof.node q15 q51)
           have q68 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q69 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q41)
           have q70 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q66 q67) (Cash.Proof.left1 _ _ _ _ _ q68 q69) (@Cash.Proof.aj ℝ _ _ _)
           have q72 := @Cash.Proof.cLeaf ℝ q3 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q73 := @Cash.Proof.cLeaf ℝ q3 q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q74 := Cash.Proof.both _ _ _ _ _ _ _ q11 q73 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
           have q75 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q30) q38 q56 (Cash.Proof.node q15 q51) Cash.Proof.z Cash.Proof.z Cash.Proof.z q72 q74 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
           have q76 := Cash.Proof.both _ _ _ _ _ _ _ q75 q45 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
           let q80 := Cash.Proof.pre ⟪v', k⟫ 1 Cash.Proof.eps
           have q82 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 b) (@Cash.Proof.normAtom ℝ q3 (⟪v', k⟫)) (@Cash.Proof.ajs ℝ _ _ _)
           have q83 := @Cash.Proof.cLeaf ℝ q3 q80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q84 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q85 := Cash.Proof.both _ _ _ _ _ _ _ q83 q84 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
           let q86 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)
           let q87 := Cash.Proof.leaf ⟨0, 1, 0⟩ q80
           let q88 := Cash.Proof.node q86 q17
           have q89 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q17 q86) (@Cash.Proof.aj ℝ q3 q87 q88)
           have q90 := @Cash.Proof.aj ℝ q3 q14 (Cash.Proof.node q87 q88)
           have q91 := Cash.Proof.normSub _ _ _ _ _ q8 (Cash.Proof.normNeg _ _ _ q82 q85) (Cash.Proof.left1 _ _ _ _ _ q89 q90)
           have q92 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q91 g
           let q93 := Cash.Proof.node q53 q51
           have q94 := @Cash.Proof.right1 ℝ _ q53 q54 q14 q51 q93 q65 (@Cash.Proof.aj ℝ q3 q53 q51)
           have q95 := Cash.Proof.right1 _ _ _ _ _ q94 (@Cash.Proof.aj ℝ q3 q56 q93)
           have q96 := Cash.Proof.left1 _ _ _ _ _ q68 (@Cash.Proof.azr ℝ q3 q86)
           have q97 := @Cash.Proof.left1 ℝ _ q87 q88 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) q86 (Cash.Proof.node q87 q86) q96 (@Cash.Proof.aj ℝ q3 q87 q86)
           have q98 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q56 q93) (Cash.Proof.node q87 q86)
           have q100 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q56 q93 _ _ _ (@Cash.Proof.right0 ℝ _ q53 q51 _ q15 _ q63 (@Cash.Proof.aj ℝ q3 q15 q51)) q67) (@Cash.Proof.both ℝ _ _ _ q87 q86 _ _ _
             (@Cash.Proof.left0 ℝ _ _ _ q87 _ _ q83 (@Cash.Proof.azl ℝ _ _)) q84 q69) (@Cash.Proof.aj ℝ _ _ _)
           have q104 := fun (q1 : ¬d + x * WithLp.fst k - r < a + ⟪u, k⟫) => have q61 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q60 (Cash.Proof.negLT _ _ _ q1) :); have q78 := (fun (q25 : Cash.Proof.Holds Cash.Proof.Kind.eq
             (Cash.Proof.node q16 q17)) => have q50 := (Cash.Proof.hadd _ _ _ _ _ q25 q49 (@Cash.Proof.both ℝ _ q16 q17 _ _ _ _ _ (@Cash.Proof.left0 ℝ _ q15 q14 _ _ _ (@Cash.Proof.aj ℝ _ q15 _) (@Cash.Proof.aj ℝ _ _ q14))
             (@Cash.Proof.ajs ℝ _ q17 _) (@Cash.Proof.aj ℝ _ _ _)) :); have q71 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q50 q61 q70 :); have q77 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q44 q71 q76 :);
             (Cash.Proof.hfalse q77 :) :); have q99 := (Cash.Proof.hadd _ _ _ _ _ q92 q61 (Cash.Proof.both _ _ _ _ _ _ _ q95 q97 q98) :); have q103 := (fun (q79 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q15 (Cash.Proof.node
             (Cash.Proof.leaf ⟨1, 0, 0⟩ q80) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))))) => have q81 := (Cash.Proof.hadd _ _ _ _ _ q79 q49 (@Cash.Proof.both ℝ _ q15 _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ q15 _)
             (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q101 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q81 q99 q100 :);
             have q102 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q44 q101 q76 :); (Cash.Proof.hfalse q102 :) :); (Or.elim (Or.imp q20 q23 q24) q78 q103 :)
           exact Classical.byContradiction q104)⟩
    · simp only [region,mem_ofPred_eq,Fence.side,mem_half,not_forall,not_lt] at hk
      obtain ⟨f,hf,hb⟩ := hk
      exact .inr ⟨f,hf,hb.lt_of_ne (clean f hf).symm⟩

/-- Transport a fixed weak tap to a lower bound on valuation. -/
lemma Guard.transport (h : W.Guard z s) (hx : W.Eval x z)
    (ok : 0 ∈ region s ∨ Away s) {u : F.M} {a : ℝ} (hu : W.Weak z (F.site u) a)
    (d : ℝ) (hd : ∀ k ∈ region s, d+x*k.fst ≤ a+⟪u,k⟫) :
    ‖W.val x z‖ ≤ exp (-d) := by
  refine exp_test (Real.exp_pos _).le ?_
  intro b hb
  rw [Real.exp_lt_exp,neg_lt_neg_iff] at hb
  suffices tap : W.Tap z (rod (S.core x) b) from tap.norm_le

  have low : Away s ∨ b < a := ok.symm.imp_right fun hz =>
    hb.trans_le (by simpa using hd 0 hz)
  simpa only [Tap,integral_zero] using
    h.improve hx hu hu b low (fun _ => 0) (integrable_zero ..) (fun _ => le_rfl)
      (fun k hk => by (set_option backward.isDefEq.respectTransparency false in
                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                       let q3 := a + ⟪u, k⟫
                       let q4 := max q3 q3
                       let q5 := 0 + q4
                       let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                       have q7 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (WithLp.fst k) 1 Cash.Proof.eps)
                       have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL x _ _ _ 1 q7) rfl
                       have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 x) (@Cash.Proof.normAtom ℝ q6 (WithLp.fst k)) q8
                       have q10 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 d) q9 (@Cash.Proof.ajs ℝ _ _ _)
                       let q11 := Cash.Proof.pre x 1 (Cash.Proof.pre (WithLp.fst k) 1 Cash.Proof.eps)
                       have q12 := @Cash.Proof.cLeaf ℝ q6 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       let q13 := Cash.Proof.pre d 1 Cash.Proof.eps
                       have q14 := @Cash.Proof.cLeaf ℝ q6 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q15 := Cash.Proof.both _ _ _ _ _ _ _ q12 q14 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                       have q16 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 a) (@Cash.Proof.normAtom ℝ q6 (⟪u, k⟫)) (@Cash.Proof.aj ℝ _ _ _)
                       let q17 := Cash.Proof.pre ⟪u, k⟫ 1 Cash.Proof.eps
                       let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
                       let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                       let q20 := Cash.Proof.node q19 q18
                       let q21 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
                       have q22 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q18 q19) (@Cash.Proof.aj ℝ q6 q20 q21)
                       have q23 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) (Cash.Proof.node q20 q21)
                       have q24 := Cash.Proof.normSub _ _ _ _ _ q16 (Cash.Proof.normNeg _ _ _ q10 q15) (Cash.Proof.left1 _ _ _ _ _ q22 q23)
                       have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 (hd _ hk)
                       have q26 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q27 := @Cash.Proof.cLeaf ℝ q6 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q28 := Cash.Proof.both _ _ _ _ _ _ _ q26 q27 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                       let q29 := Cash.Proof.pre q4 1 Cash.Proof.eps
                       let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
                       let q31 := Cash.Proof.leaf ⟨0, 1, 0⟩ q17
                       have q32 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) (Cash.Proof.node q31 q30)
                       have q33 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q30 q31) q32
                       have q34 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) (Cash.Proof.normNeg _ _ _ q16 q28) q33
                       have q35 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q34 (And.left (@Cash.Rules.max_rule ℝ q6 q3 q3))
                       have q36 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 b) q9 (@Cash.Proof.aj ℝ _ _ _)
                       have q37 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.azl ℝ q6 q30)
                       have q38 := @Cash.Proof.cLeaf ℝ q6 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       let q39 := Cash.Proof.leaf ⟨0, 1, 0⟩ q29
                       let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                       have q41 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.node q40 q39)
                       have q42 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q40 q39) q41
                       have q43 := Cash.Proof.normSub _ _ _ _ _ q36 (@Cash.Proof.normNeg ℝ _ q5 q30 q39 q37 q38) q42
                       have q46 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q47 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 b) q46
                       have q48 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
                       have q49 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 d) q47 q48
                       have q50 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q49 hb
                       have q52 := @Cash.Proof.cLeaf ℝ q6 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q53 := Cash.Proof.both _ _ _ _ _ _ _ q52 q27 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                       have q54 := @Cash.Proof.cLeaf ℝ q6 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q55 := @Cash.Proof.both ℝ _ q20 q21 (Cash.Proof.node q40 q31) (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) Cash.Proof.z Cash.Proof.z Cash.Proof.z q53 q54 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                       have q56 := Cash.Proof.both _ _ _ _ _ _ _ q26 q55 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                       have q58 := fun (q1 : ¬b + x * WithLp.fst k ≤ q5) => have q44 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q43 (Cash.Proof.negLE _ _ _ q1) :); have q45 := (Cash.Proof.hadd _ _ _ _ _ q35 q44
                         (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.both ℝ _ q31 q30 q40 q39 _ _ _ (@Cash.Proof.ajs ℝ _ q31 q40) q38 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                         have q51 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q45 q50 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q46 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)
                         (@Cash.Proof.aj ℝ _ _ _)) :); have q57 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q25 q51 q56 :); (Cash.Proof.hfalse q57 :)
                       exact Classical.byContradiction q58))

lemma Guard.zero (h : W.Guard z s) (hx : W.Eval x z) (ok : Away s)
    (empty : region s = ∅) : W.val x z = 0 := by
  refine norm_le_zero_iff.mp (exp_test le_rfl fun a _ => ?_)
  have g := hx
  obtain ⟨b,hb⟩ := g
  rw [← site_core F x] at hb
  exact h.transport hx (.inr ok) hb.weak a (by simp [empty])

end World
end OAI.NumberTheory.RankCircuits.Virtual
