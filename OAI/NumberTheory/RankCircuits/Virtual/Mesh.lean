-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Spectrum.Arena
public import OAI.NumberTheory.RankCircuits.Cash

/-!
# Horizontal subdivision; stability
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]


variable {F : Frame S} {U V : Set F.M}

/-- Abstract projection-gluing predicate. -/
def Glues (F : Frame S) (P : Set F.M → Prop) : Prop :=
  ∀ ⦃U x b⦄, IsCut U x b → P (U ∩ half x b) → P (U ∩ half (-x) (-b)) → P U

structure Mesh (F : Frame S) (i : Band) (T : Finset Band) (ε : ℝ) : Prop where
  tiny (j : Band) (h : j ∈ T) : i.a ≤ j.a ∧ j.b ≤ i.b ∧ j.b - j.a < ε
  use {P} (h : Glues F P) {U : Set F.M} (hU : IsCell U) (hs : U ⊆ F.slab i)
    (ok : ∀ j ∈ T, ∀ V, IsCell V → V ⊆ U → V ⊆ F.slab j → P V) : P U

lemma mesh (F : Frame S) (i : Band) {ε : ℝ} (he : 0 < ε) :
    ∃ T, Mesh F i T ε := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((i.b - i.a) / ε) (by norm_num : (1:ℝ) < 2)
  have h := (div_lt_iff₀ he).mp hn
  clear hn
  induction n generalizing i with
  | zero =>
    refine ⟨{i},?_,?_⟩
    · simpa using h
    intro P _ U hu hs a
    exact a i (by simp) U hu subset_rfl hs
  | succ n ih =>
    let m := (i.a + i.b)/2
    have mp : 0 < m := by (set_option backward.isDefEq.respectTransparency false in
                           let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                           let q3 := Cash.Proof.pre i.a 1 Cash.Proof.eps
                           have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 i.a) q4
                           have q6 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i.b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                           have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 i.b) q5 q6
                           have q8 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q7 (Band.lt i)
                           have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                           have q10 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                           have q11 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q2 2) q10
                           have q12 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i.b 1 Cash.Proof.eps))
                           have q13 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 i.a) (@Cash.Proof.normAtom ℝ q2 i.b) q12
                           have q14 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre i.b 1 Cash.Proof.eps)
                           have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q14 rfl
                           have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q2 q3) rfl
                           have q17 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre i.b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ q3)
                           have q18 := Cash.Proof.normMul _ _ _ _ _ q13 q11 (Cash.Proof.mulL _ _ _ _ _ _ q15 q16 q17)
                           have q19 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (i.a + i.b) 2) q18
                           have q20 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre i.b 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                           have q21 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                           have q22 := Cash.Proof.both _ _ _ _ _ _ _ q20 q21 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                           have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q19 q22) (@Cash.Proof.azl ℝ _ _)
                           have q25 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) q14 rfl
                           have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q3) rfl
                           have q27 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre i.b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                           have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                           have q30 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                           have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 i.a) q29 q30
                           have q32 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q31 (Band.pos i)
                           have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q3) rfl
                           have q34 := Cash.Proof.hmul _ _ _ _ _ q32 (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q33
                           have q35 := @Cash.Proof.aLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q36 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre i.b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                           have q38 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre i.b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q39 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q40 := Cash.Proof.both _ _ _ _ _ _ _ q38 q39 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                           have q42 := fun (q1 : ¬0 < m) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 (Cash.Proof.negLT _ _ _ q1) :); have q28 := (Cash.Proof.hmul _ _ _ _ _ q24 (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl)
                             (Cash.Proof.mulL _ _ _ _ _ _ q25 q26 q27) :); have q37 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q28 q34 (Cash.Proof.left1 _ _ _ _ _ q35 q36) :);
                             have q41 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q37 q40 :); (Cash.Proof.hfalse q41 :)
                           exact Classical.byContradiction q42)
    obtain ⟨t,ht⟩ := ih ⟨i.a,m,i.pos,by (set_option backward.isDefEq.respectTransparency false in
                                         let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                         have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         have q4 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                         have q5 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q2 2) q4
                                         have q6 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i.a 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i.b 1 Cash.Proof.eps))
                                         have q7 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 i.a) (@Cash.Proof.normAtom ℝ q2 i.b) q6
                                         have q8 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre i.b 1 Cash.Proof.eps)
                                         have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q8 rfl
                                         have q10 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre i.a 1 Cash.Proof.eps)
                                         have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q10 rfl
                                         have q12 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre i.b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre i.a 1 Cash.Proof.eps))
                                         have q13 := Cash.Proof.normMul _ _ _ _ _ q7 q5 (Cash.Proof.mulL _ _ _ _ _ _ q9 q11 q12)
                                         have q14 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (i.a + i.b) 2) q13
                                         have q15 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre i.b 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                         have q16 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre i.a 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                         have q17 := Cash.Proof.both _ _ _ _ _ _ _ q15 q16 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                         have q18 := @Cash.Proof.aLeaf ℝ q2 (Cash.Proof.pre i.a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                         have q19 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre i.b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre i.a 1 Cash.Proof.eps))
                                         have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 i.a) (Cash.Proof.normNeg _ _ _ q14 q17) (Cash.Proof.right1 _ _ _ _ _ q18 q19)
                                         have q22 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre i.a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 i.a) q22
                                         have q24 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i.b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre i.a 1 Cash.Proof.eps))
                                         have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 i.b) q23 q24
                                         have q26 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 (Band.lt i)
                                         have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q10 rfl
                                         have q28 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre i.b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre i.a 1 Cash.Proof.eps))
                                         have q29 := Cash.Proof.hmul _ _ _ _ _ q26 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q9 q27 q28)
                                         have q30 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre i.b 1 Cash.Proof.eps) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                         have q31 := Cash.Proof.both _ _ _ _ _ _ _ q30 q16 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                         have q33 := fun (q1 : ¬i.a < m) => have q21 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q20 (Cash.Proof.negLT _ _ _ q1) :); have q32 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q21 q29 q31 :);
                                           (Cash.Proof.hfalse q32 :)
                                         exact Classical.byContradiction q33)⟩ (by change m - i.a < _; (set_option backward.isDefEq.respectTransparency false in
                                                                                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                        let q3 : ℝ := 2 ^ n
                                                                                                        let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                                        have q5 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                                                        have q6 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 2) q5
                                                                                                        let q7 := Cash.Proof.pre i.a 1 Cash.Proof.eps
                                                                                                        let q8 := Cash.Proof.pre i.b 1 Cash.Proof.eps
                                                                                                        have q9 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
                                                                                                        have q10 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 i.a) (@Cash.Proof.normAtom ℝ q4 i.b) q9
                                                                                                        have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
                                                                                                        have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
                                                                                                        have q13 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 1⟩ q7) (Cash.Proof.leaf ⟨1, 0, 1⟩ q8)
                                                                                                        have q14 := Cash.Proof.normMul _ _ _ _ _ q10 q6 (Cash.Proof.mulL _ _ _ _ _ _ q11 q12 q13)
                                                                                                        have q15 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (i.a + i.b) 2) q14
                                                                                                        have q16 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                        have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 i.a) q16
                                                                                                        have q18 := @Cash.Proof.aLeaf ℝ q4 q7 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
                                                                                                        have q19 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 1⟩ q7) (Cash.Proof.leaf ⟨1, 0, 1⟩ q8)
                                                                                                        have q20 := Cash.Proof.normSub _ _ _ _ _ q15 q17 (Cash.Proof.left0 _ _ _ _ _ q18 q19)
                                                                                                        have q21 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre ε 1 Cash.Proof.eps)
                                                                                                        have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q21) rfl
                                                                                                        have q23 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) (@Cash.Proof.normAtom ℝ q4 ε) q22
                                                                                                        let q24 := Cash.Proof.pre q3 1 (Cash.Proof.pre ε 1 Cash.Proof.eps)
                                                                                                        have q25 := @Cash.Proof.cLeaf ℝ q4 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                        have q26 := Cash.Proof.normSub _ _ _ _ _ q20 (Cash.Proof.normNeg _ _ _ q23 q25) (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                                                                                                          (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                                                                        have q28 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q4 2)
                                                                                                        have q29 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre q3 1 Cash.Proof.eps)
                                                                                                        have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q29 rfl
                                                                                                        have q31 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) q28 q30
                                                                                                        have q32 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q21) rfl
                                                                                                        let q33 := Cash.Proof.leaf ⟨2, 0, 0⟩ q24
                                                                                                        have q34 := @Cash.Proof.normMul ℝ _ (2 ^ (n + 1)) ε (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                                                                          ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps)) q33 (Eq.trans (@Cash.Rules.powAdd ℝ q4 2 n 1) q31) (@Cash.Proof.normAtom ℝ q4 ε) q32
                                                                                                        have q35 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                        have q36 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                        have q37 := Cash.Proof.both _ _ _ _ _ _ _ q35 q36 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                                                        have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 i.b) q17
                                                                                                          (@Cash.Proof.ajs ℝ _ _ _)) q37
                                                                                                        have q39 := @Cash.Proof.aj ℝ q4 q33 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
                                                                                                        have q40 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.node q33 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8))
                                                                                                        have q41 := Cash.Proof.normSub _ _ _ _ _ q34 q38 (Cash.Proof.right1 _ _ _ _ _ q39 q40)
                                                                                                        have q42 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q41 h
                                                                                                        have q43 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q24) (@Eq.refl Bool true)
                                                                                                        have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
                                                                                                        let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
                                                                                                        have q46 := @Cash.Proof.aj ℝ q4 q45 (Cash.Proof.leaf ⟨0, 1, 1⟩ q8)
                                                                                                        have q47 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 1⟩ q7) (Cash.Proof.node q45 (Cash.Proof.leaf ⟨0, 1, 1⟩ q8))
                                                                                                        have q48 := Cash.Proof.mulL _ _ _ _ _ _ q11 (Cash.Proof.mulL _ _ _ _ _ _ q43 q44 q46) q47
                                                                                                        have q49 := Cash.Proof.hmul _ _ _ _ _ q42 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q48
                                                                                                        have q51 := fun (q1 : ¬m - i.a < q3 * ε) => have q27 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q26 (Cash.Proof.negLT _ _ _ q1) :);
                                                                                                          have q50 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q27 q49 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q7 _ _
                                                                                                          (@Eq.refl Bool true)) (@Cash.Proof.both ℝ _ _ _ q45 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q24 _ _ (@Eq.refl Bool true))
                                                                                                          (@Cash.Proof.cLeaf ℝ _ q8 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :);
                                                                                                          (Cash.Proof.hfalse q50 :)
                                                                                                        exact Classical.byContradiction q51))
    obtain ⟨s,hs⟩ := ih ⟨m,i.b,mp,by (set_option backward.isDefEq.respectTransparency false in
                                      let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                      have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      have q4 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                      have q5 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q2 2) q4
                                      have q6 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i.a 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i.b 1 Cash.Proof.eps))
                                      have q7 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 i.a) (@Cash.Proof.normAtom ℝ q2 i.b) q6
                                      have q8 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre i.a 1 Cash.Proof.eps)
                                      have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q8 rfl
                                      have q10 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre i.b 1 Cash.Proof.eps)
                                      have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q10 rfl
                                      have q12 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre i.a 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre i.b 1 Cash.Proof.eps))
                                      have q13 := Cash.Proof.normMul _ _ _ _ _ q7 q5 (Cash.Proof.mulL _ _ _ _ _ _ q9 q11 q12)
                                      have q14 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (i.a + i.b) 2) q13
                                      have q15 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre i.b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 i.b) q15
                                      have q17 := @Cash.Proof.aLeaf ℝ q2 (Cash.Proof.pre i.b 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
                                      have q18 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre i.a 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre i.b 1 Cash.Proof.eps))
                                      have q19 := Cash.Proof.normSub _ _ _ _ _ q14 q16 (Cash.Proof.left1 _ _ _ _ _ q17 q18)
                                      have q21 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre i.a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 i.a) q21
                                      have q23 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i.b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre i.a 1 Cash.Proof.eps))
                                      have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 i.b) q22 q23
                                      have q25 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q24 (Band.lt i)
                                      have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q8 rfl
                                      have q27 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre i.a 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre i.b 1 Cash.Proof.eps))
                                      have q28 := Cash.Proof.hmul _ _ _ _ _ q25 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q26 q11 q27)
                                      have q29 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre i.a 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                      have q30 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre i.b 1 Cash.Proof.eps) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                      have q31 := Cash.Proof.both _ _ _ _ _ _ _ q29 q30 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                      have q33 := fun (q1 : ¬m < i.b) => have q20 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 (Cash.Proof.negLT _ _ _ q1) :); have q32 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q20 q28 q31 :);
                                        (Cash.Proof.hfalse q32 :)
                                      exact Classical.byContradiction q33)⟩ (by change i.b - m < _; (set_option backward.isDefEq.respectTransparency false in
                                                                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                     let q3 : ℝ := 2 ^ n
                                                                                                     let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                                     have q5 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q4 2)
                                                                                                     have q6 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre q3 1 Cash.Proof.eps)
                                                                                                     have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q6 rfl
                                                                                                     have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) q5 q7
                                                                                                     have q9 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre ε 1 Cash.Proof.eps)
                                                                                                     have q10 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q9) rfl
                                                                                                     have q11 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.powAdd ℝ q4 2 n 1) q8) (@Cash.Proof.normAtom ℝ q4 ε) q10
                                                                                                     let q12 := Cash.Proof.pre i.b 1 Cash.Proof.eps
                                                                                                     have q13 := @Cash.Proof.cLeaf ℝ q4 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                     let q14 := Cash.Proof.pre i.a 1 Cash.Proof.eps
                                                                                                     have q15 := @Cash.Proof.cLeaf ℝ q4 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                     have q16 := Cash.Proof.both _ _ _ _ _ _ _ q13 q15 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                                                     have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                                                       (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.aj ℝ _ _ _)) q16
                                                                                                     have q18 := Cash.Proof.normSub _ _ _ _ _ q11 q17 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                                                                     have q19 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 h
                                                                                                     have q20 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                                                     have q21 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 2) q20
                                                                                                     have q22 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q14) (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)
                                                                                                     have q23 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 i.a) (@Cash.Proof.normAtom ℝ q4 i.b) q22
                                                                                                     have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q12) rfl
                                                                                                     have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q14) rfl
                                                                                                     let q26 := Cash.Proof.leaf ⟨1, 0, 1⟩ q12
                                                                                                     have q27 := @Cash.Proof.aj ℝ q4 q26 (Cash.Proof.leaf ⟨1, 0, 1⟩ q14)
                                                                                                     have q28 := Cash.Proof.normMul _ _ _ _ _ q23 q21 (Cash.Proof.mulL _ _ _ _ _ _ q24 q25 q27)
                                                                                                     have q29 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (i.a + i.b) 2) q28
                                                                                                     have q30 := @Cash.Proof.cLeaf ℝ q4 q12 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                                                                     have q31 := @Cash.Proof.cLeaf ℝ q4 q14 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                                                                     have q32 := Cash.Proof.both _ _ _ _ _ _ _ q30 q31 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                                                     have q33 := @Cash.Proof.aLeaf ℝ q4 q12 (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                                                                     let q34 := Cash.Proof.leaf ⟨0, 1, 1⟩ q14
                                                                                                     have q35 := Cash.Proof.right0 _ _ _ _ _ q33 (@Cash.Proof.aj ℝ q4 q26 q34)
                                                                                                     have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 i.b) (Cash.Proof.normNeg _ _ _ q29 q32) q35
                                                                                                     have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q9) rfl
                                                                                                     have q38 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) (@Cash.Proof.normAtom ℝ q4 ε) q37
                                                                                                     let q39 := Cash.Proof.pre q3 1 (Cash.Proof.pre ε 1 Cash.Proof.eps)
                                                                                                     have q40 := @Cash.Proof.cLeaf ℝ q4 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                     let q41 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
                                                                                                     have q42 := @Cash.Proof.aj ℝ q4 q26 (Cash.Proof.node q41 q34)
                                                                                                     have q43 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q34 q41) q42
                                                                                                     have q44 := Cash.Proof.normSub _ _ _ _ _ q36 (Cash.Proof.normNeg _ _ _ q38 q40) q43
                                                                                                     have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q12) rfl
                                                                                                     have q47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q39) (@Eq.refl Bool true)
                                                                                                     have q48 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q14) rfl
                                                                                                     let q49 := Cash.Proof.leaf ⟨0, 2, 0⟩ q39
                                                                                                     have q50 := @Cash.Proof.aj ℝ q4 q49 (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
                                                                                                     have q51 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (Cash.Proof.node q49 (Cash.Proof.leaf ⟨0, 1, 0⟩ q14))
                                                                                                     have q52 := Cash.Proof.mulL _ _ _ _ _ _ q46 (Cash.Proof.mulL _ _ _ _ _ _ q47 q48 q50) q51
                                                                                                     have q55 := fun (q1 : ¬i.b - m < q3 * ε) => have q45 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q44 (Cash.Proof.negLT _ _ _ q1) :);
                                                                                                       have q53 := (Cash.Proof.hmul _ _ _ _ _ q45 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q52 :);
                                                                                                       have q54 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q19 q53 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q12 _ _
                                                                                                       (@Eq.refl Bool true)) (@Cash.Proof.both ℝ _ _ _ q49 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q39 _ _ (@Eq.refl Bool true))
                                                                                                       (@Cash.Proof.cLeaf ℝ _ q14 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :);
                                                                                                       (Cash.Proof.hfalse q54 :)
                                                                                                     exact Classical.byContradiction q55))
    refine ⟨t ∪ s, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_union.mp hj with h|h
      · obtain ⟨a,b,c⟩ := ht.tiny j h
        exact ⟨a,b.trans (show m ≤ _ by (set_option backward.isDefEq.respectTransparency false in
                                         let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                         have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre i.a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 i.a) q3
                                         have q5 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i.b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre i.a 1 Cash.Proof.eps))
                                         have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 i.b) q4 q5
                                         have q7 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q6 (Band.lt i)
                                         have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         have q9 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                         have q10 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q2 2) q9
                                         have q11 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i.a 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i.b 1 Cash.Proof.eps))
                                         have q12 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 i.a) (@Cash.Proof.normAtom ℝ q2 i.b) q11
                                         have q13 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre i.a 1 Cash.Proof.eps)
                                         have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q13 rfl
                                         have q15 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre i.b 1 Cash.Proof.eps)
                                         have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q15 rfl
                                         have q17 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre i.a 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre i.b 1 Cash.Proof.eps))
                                         have q18 := Cash.Proof.normMul _ _ _ _ _ q12 q10 (Cash.Proof.mulL _ _ _ _ _ _ q14 q16 q17)
                                         have q19 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (i.a + i.b) 2) q18
                                         have q20 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre i.b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 i.b) q20
                                         have q22 := @Cash.Proof.aLeaf ℝ q2 (Cash.Proof.pre i.b 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
                                         have q23 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre i.a 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre i.b 1 Cash.Proof.eps))
                                         have q24 := Cash.Proof.normSub _ _ _ _ _ q19 q21 (Cash.Proof.left1 _ _ _ _ _ q22 q23)
                                         have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
                                         have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) q15 rfl
                                         have q28 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i.a 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre i.b 1 Cash.Proof.eps))
                                         have q30 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre i.a 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q31 := Cash.Proof.both _ _ _ _ _ _ _ q30 q20 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                         have q33 := fun (q1 : ¬m ≤ i.b) => have q25 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q24 (Cash.Proof.negLE _ _ _ q1) :); have q29 := (Cash.Proof.hmul _ _ _ _ _ q25 (@Cash.Proof.hpos ℝ q2
                                           (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q26 q27 q28) :); have q32 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q29 q31 :); (Cash.Proof.hfalse q32 :)
                                         exact Classical.byContradiction q33)),c⟩
      · obtain ⟨a,b,c⟩ := hs.tiny j h
        exact ⟨(show i.a ≤ m by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                 have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre i.a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 i.a) q3
                                 have q5 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i.b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre i.a 1 Cash.Proof.eps))
                                 have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 i.b) q4 q5
                                 have q7 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q6 (Band.lt i)
                                 have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 have q9 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                 have q10 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q2 2) q9
                                 have q11 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i.a 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i.b 1 Cash.Proof.eps))
                                 have q12 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 i.a) (@Cash.Proof.normAtom ℝ q2 i.b) q11
                                 have q13 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre i.b 1 Cash.Proof.eps)
                                 have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q13 rfl
                                 have q15 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre i.a 1 Cash.Proof.eps)
                                 have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q15 rfl
                                 have q17 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre i.b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre i.a 1 Cash.Proof.eps))
                                 have q18 := Cash.Proof.normMul _ _ _ _ _ q12 q10 (Cash.Proof.mulL _ _ _ _ _ _ q14 q16 q17)
                                 have q19 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (i.a + i.b) 2) q18
                                 have q20 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre i.b 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                 have q21 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre i.a 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                 have q22 := Cash.Proof.both _ _ _ _ _ _ _ q20 q21 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                 have q23 := @Cash.Proof.aLeaf ℝ q2 (Cash.Proof.pre i.a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                 have q24 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre i.b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre i.a 1 Cash.Proof.eps))
                                 have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 i.a) (Cash.Proof.normNeg _ _ _ q19 q22) (Cash.Proof.right1 _ _ _ _ _ q23 q24)
                                 have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) q13 rfl
                                 have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                                 have q29 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre i.b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i.a 1 Cash.Proof.eps))
                                 have q31 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre i.b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q32 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre i.a 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q33 := Cash.Proof.both _ _ _ _ _ _ _ q31 q32 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                 have q35 := fun (q1 : ¬i.a ≤ m) => have q26 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 (Cash.Proof.negLE _ _ _ q1) :); have q30 := (Cash.Proof.hmul _ _ _ _ _ q26 (@Cash.Proof.hpos ℝ q2
                                   (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q27 q28 q29) :); have q34 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q30 q33 :); (Cash.Proof.hfalse q34 :)
                                 exact Classical.byContradiction q35)).trans a,b,c⟩
    intro P g U hu hb a
    have cut : IsCut U F.H m := ⟨hu,F.H_ne_zero,fun _ => mp.ne'⟩
    refine g cut (ht.use g cut.left ?_ ?_) (hs.use g cut.flip.left ?_ ?_)
    · exact fun k hk => ⟨(hb hk.1).1,by simpa only [mem_half,F.inner_H] using hk.2⟩
    · exact fun _ h V g hv => a _ (Finset.mem_union_left _ h) V g (hv.trans inter_subset_left)
    · exact fun k hk =>
        ⟨by simpa only [mem_half,inner_neg_left, F.inner_H, neg_lt_neg_iff] using hk.2, (hb hk.1).2⟩
    · exact fun _ h V g hv => a _ (Finset.mem_union_right _ h) V g (hv.trans inter_subset_left)

/-- Bound on a projected element, on a slab. -/
lemma glue {A : Type*} [NormedCommRing A] [IsUltrametricDist A] [Algebra L A]
    (act : Action S L A) (F : Frame S) (z : A) (m : ℝ) :
    Glues F (fun V => ‖act.e F V z‖ ≤ m) := by
  intro U x b c l r
  rw [← act.cut F c z]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le l r)

/-- Piecewise sufficient conditions to meet a constraint. -/
lemma via_mesh {α : Type} {N : Word S L α → ℝ} (R : Realizable.{1} N)
    {w : Word S L α} (h : IsCell U) {i} (hi : U ⊆ F.slab i) {g : ℝ → ℝ}
    {T δ} (m : Mesh F i T δ)
    (ok : ∀ j ∈ T, ∃ t, (∀ k ∈ U ∩ F.slab j, g k.fst ≤ t) ∧
      N (w.cut F (U ∩ F.slab j) (h.inter (F.slab_cell j))) ≤ exp (-t)) :
    Meets N w F U g := by
  obtain ⟨M,x,val⟩ := R
  intro V sub v b hb
  rw [← val, Model.Symbol.eval]
  refine m.use (glue M.act F (x.eval w) (exp (-b))) v (sub.trans hi) ?_
  intro j hj Z hZ zv zj
  obtain ⟨t,tg,g⟩ := ok j hj
  rcases Z.eq_empty_or_nonempty with e|⟨k,hk⟩
  · rw [e, M.act.empty, norm_zero]; exact Real.exp_nonneg _
  have zh : Z ⊆ U ∩ F.slab j := subset_inter (zv.trans sub) zj
  have bt := (hb k (zv hk)).trans (tg k (zh hk))
  rw [← val, Model.Symbol.eval] at g
  have a := M.contraction F hZ (M.act.e F (U ∩ F.slab j) (x.eval w))
  rw [M.act.inter F hZ (h.inter (F.slab_cell j)), inter_eq_left.mpr zh] at a
  exact a.trans (g.trans (Real.exp_le_exp.mpr (neg_le_neg bt)))

lemma stable (S : Scene) (L : Type) [NormedField L] : EnvelopeStable S L := by
  intro α N F U h g hg w hw ε he
  obtain ⟨i,hi⟩ := h.bounded
  obtain ⟨δ,hδ,mod⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a:=i.a) (b:=i.b)).uniformContinuousOn_of_continuous hg.continuousOn) (ε/4) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                                                                     let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                                     have q4 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                                     have q5 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 4) q4
                                                                                                     let q6 := Cash.Proof.pre ε 1 Cash.Proof.eps
                                                                                                     have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                                                                                                     have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ε) q5 q7
                                                                                                     have q9 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
                                                                                                     have q10 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 ε 4) q8) q9
                                                                                                     have q11 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 3⟩ q6)
                                                                                                     have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q10 q11
                                                                                                     have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                                     have q15 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                                                                                                     have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ε) q14 q15
                                                                                                     have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 he
                                                                                                     have q18 := Cash.Proof.hmul _ _ _ _ _ q17 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 3⟩) rfl) q7
                                                                                                     have q19 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
                                                                                                     have q21 := fun (q1 : ¬ε / 4 > 0) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (Cash.Proof.negLT _ _ _ q1) :);
                                                                                                       have q20 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q13 q18 q19 :); (Cash.Proof.hfalse q20 :)
                                                                                                     exact Classical.byContradiction q21))
  obtain ⟨T,m⟩ := mesh F i hδ
  let c (j : Band) := w.cut F (U ∩ F.slab j) (h.cell.inter (F.slab_cell j))
  let t (j : Band) := g j.a - ε/2
  have osc (j) (hj : j ∈ T) (k : F.M) (hk : k ∈ U ∩ F.slab j) :
      |g k.fst - g j.a| < ε/4 := by
    obtain ⟨a,b,d⟩ := m.tiny j hj
    apply mod _ (Ioo_subset_Icc_self (hi hk.1)) _ ⟨a,j.lt.le.trans b⟩
    rw [Real.dist_eq]; (set_option backward.isDefEq.respectTransparency false in
                        let q2 := WithLp.fst k - j.a
                        let q3 := |q2|
                        let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                        let q6 := Cash.Proof.pre j.a 1 Cash.Proof.eps
                        have q7 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 j.a) q7
                        let q9 := Cash.Proof.pre (WithLp.fst k) 1 Cash.Proof.eps
                        let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                        let q11 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                        have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (WithLp.fst k)) q8 (@Cash.Proof.ajs ℝ q5 q10 q11)
                        have q13 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q13
                        let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)
                        let q16 := Cash.Proof.node q11 q15
                        have q17 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q11 q15) (@Cash.Proof.aj ℝ q5 q16 q10)
                        have q19 := fun (q4 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q12 q14 q17) q4
                        have q21 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q22 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q23 := Cash.Proof.both _ _ _ _ _ _ _ q21 q22 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                        let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                        let q25 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                        have q26 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q24 q15) q25
                        have q27 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q24 q15) q26
                        have q28 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q12 q23) q14 q27
                        have q30 := fun (q20 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q28 q20
                        have q31 := And.right (And.right (@Cash.Rules.abs_rule ℝ q5 q2))
                        have q33 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre δ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 δ) q33
                        have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q34 (@Cash.Proof.aj ℝ _ _ _)
                        let q37 := Cash.Proof.pre j.b 1 Cash.Proof.eps
                        have q38 := @Cash.Proof.cLeaf ℝ q5 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q39 := Cash.Proof.both _ _ _ _ _ _ _ q21 q38 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                        have q40 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q11 _ (@Cash.Proof.normAtom ℝ _ _) q8 (@Cash.Proof.ajs ℝ _ _ q11)) q39
                        let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre δ 1 Cash.Proof.eps)
                        have q42 := @Cash.Proof.aj ℝ q5 q41 (Cash.Proof.leaf ⟨0, 1, 0⟩ q37)
                        have q43 := @Cash.Proof.aj ℝ q5 q24 (Cash.Proof.node q41 (Cash.Proof.leaf ⟨0, 1, 0⟩ q37))
                        have q44 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 δ) q40 (Cash.Proof.right1 _ _ _ _ _ q42 q43)
                        have q45 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q44 d
                        have q46 := @Cash.Proof.cLeaf ℝ q5 q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q47 := Cash.Proof.right1 _ _ _ _ _ q46 (@Cash.Proof.azr ℝ q5 q25)
                        have q48 := Cash.Proof.left1 _ _ _ _ _ q47 (@Cash.Proof.aj ℝ q5 q41 q25)
                        have q49 := @Cash.Proof.aj ℝ q5 q24 (Cash.Proof.node q41 q25)
                        have q50 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q25 _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ q10 q25 (@Cash.Proof.normAtom ℝ q5 (WithLp.fst k)) q22)
                          (@Cash.Proof.ajs ℝ _ _ q25)) (And.right (And.right hk))
                        have q51 := Cash.Proof.hadd _ _ _ _ _ q45 q50 (Cash.Proof.left1 _ _ _ _ _ q48 q49)
                        have q56 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (And.left (And.right hk))
                        have q57 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                        have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q9) rfl
                        have q59 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ q6) (Cash.Proof.leaf ⟨2, 0, 0⟩ q9)
                        have q60 := Cash.Proof.hmul _ _ _ _ _ q56 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q57 q58 q59)
                        have q61 := @Cash.Proof.aLeaf ℝ q5 q9 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q62 := @Cash.Proof.aj ℝ q5 q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q37)
                        have q63 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ q6) (Cash.Proof.node q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q37))
                        have q64 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q61 q62) q63
                        have q65 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q60 q50 q64
                        have q66 := @Cash.Proof.aLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q67 := Cash.Proof.right1 _ _ _ _ _ q46 (@Cash.Proof.azr ℝ q5 q10)
                        have q68 := Cash.Proof.left1 _ _ _ _ _ q67 (@Cash.Proof.aj ℝ q5 q41 q10)
                        have q69 := @Cash.Proof.aj ℝ q5 q11 (Cash.Proof.node q41 q10)
                        have q70 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q45 q65 (Cash.Proof.both _ _ _ _ _ _ _ q66 q68 q69)
                        have q73 := fun (q1 : ¬q3 < δ) => have q36 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q35 (Cash.Proof.negLT _ _ _ q1) :); have q52 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q36 q51
                          (@Cash.Proof.both ℝ _ _ _ q24 _ _ q25 _ (@Cash.Proof.ajs ℝ _ _ q24) (@Cash.Proof.right0 ℝ _ q41 q25 _ _ q25 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ q25)) (@Cash.Proof.aj ℝ _ _ q25)) :);
                          have q54 := (fun (q32 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q16 q10)) => have q53 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q32 q52 (@Cash.Proof.both ℝ _ q16 q10 _ q25 _ _ _
                          (@Cash.Proof.both ℝ _ q11 q15 q24 _ _ _ _ q21 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) q22 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q53 :) :);
                          have q55 := (Or.resolve_left (Or.imp q19 q30 (And.right q31)) q54 :); have q71 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q36 q70 (@Cash.Proof.both ℝ _ _ _ q11 _ _ q10 _ (@Cash.Proof.ajs ℝ _ _ q11)
                          (@Cash.Proof.right0 ℝ _ q41 q10 _ _ q10 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ q10)) (@Cash.Proof.aj ℝ _ _ q10)) :); have q72 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q55 q71
                          (@Cash.Proof.both ℝ _ _ q25 _ q10 _ _ _ (@Cash.Proof.both ℝ _ q24 q15 q11 _ _ _ _ q7 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q9 _ _ rfl)
                          (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q72 :)
                        exact Classical.byContradiction q73)
  have : ∀ᶠ N' in 𝓝 N, ∀ j ∈ T, N' (c j) < exp (-(t j)) := by
    apply (eventually_all_finset T).mpr
    intro j hj
    apply (isOpen_lt (continuous_apply (c j)) continuous_const).eventually_mem
    exact (hw _ inter_subset_left _ (g j.a - ε/4) (fun k hk => by (set_option backward.isDefEq.respectTransparency false in
                                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                                   let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                   have q4 := @Cash.Proof.normAtom ℝ q3 (|g (WithLp.fst k) - g j.a|)
                                                                   have q5 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (g j.a) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (g j.a)) q5
                                                                   have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (g (WithLp.fst k))) q6 (@Cash.Proof.ajs ℝ _ _ _)
                                                                   have q8 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (g j.a) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q9 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (g (WithLp.fst k)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q10 := Cash.Proof.both _ _ _ _ _ _ _ q8 q9 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                   have q11 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (g (WithLp.fst k)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q12 := Cash.Proof.both _ _ _ _ _ _ _ q5 q11 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                   have q13 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q7 q10) q12
                                                                   have q14 := Cash.Proof.normSub _ _ _ _ _ q4 q13 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                                   have q15 := @Cash.Rules.abs_rule ℝ q3 (g (WithLp.fst k) - g j.a)
                                                                   have q16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 (And.left (And.right (And.right q15)))
                                                                   have q17 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                   have q18 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 4) q17
                                                                   have q19 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre ε 1 Cash.Proof.eps)
                                                                   have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) q19 rfl
                                                                   have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ε) q18 q20
                                                                   have q22 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre ε 1 Cash.Proof.eps) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
                                                                   have q23 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 ε 4) q21) q22
                                                                   have q24 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (g j.a) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 3⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
                                                                   have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (g j.a)) q23 q24
                                                                   have q26 := Cash.Proof.normSub _ _ _ _ _ q25 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (g (WithLp.fst k))) q9) (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q28 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre |g (WithLp.fst k) - g j.a| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q29 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 3⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |g
                                                                     (WithLp.fst k) - g j.a| 1 Cash.Proof.eps))
                                                                   have q30 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 ε 4) q21) (Cash.Proof.normNeg _ _ _ q4 q28) q29
                                                                   have q31 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q30 (osc _ hj _ hk)
                                                                   have q34 := fun (q1 : ¬g j.a - ε / 4 ≤ g (WithLp.fst k)) => have q27 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q26 (Cash.Proof.negLE _ _ _ q1) :);
                                                                     have q32 := (Cash.Proof.hadd _ _ _ _ _ q27 q31 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                                     (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :); have q33 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q16 q32
                                                                     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q8 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q9 q28 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :);
                                                                     (Cash.Proof.hfalse q33 :)
                                                                   exact Classical.byContradiction q34))).trans_lt
      (Real.exp_lt_exp.mpr (by unfold t; (set_option backward.isDefEq.respectTransparency false in
                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                          have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                          let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                          have q5 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                          have q6 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 4) q5
                                          let q7 := Cash.Proof.pre ε 1 Cash.Proof.eps
                                          have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
                                          have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 ε) q6 q8
                                          have q10 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
                                          have q11 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 ε 4) q9) q10
                                          let q12 := Cash.Proof.pre (g j.a) 1 Cash.Proof.eps
                                          have q13 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (Cash.Proof.leaf ⟨0, 1, 3⟩ q7)
                                          have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (g j.a)) q11 q13
                                          have q15 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
                                          have q16 := @Cash.Proof.cLeaf ℝ q4 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q17 := Cash.Proof.both _ _ _ _ _ _ _ q15 q16 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                          have q18 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                          have q19 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 2) q18
                                          have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
                                          have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 ε) q19 q20
                                          have q22 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                          have q23 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 ε 2) q21) q22
                                          have q24 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (Cash.Proof.leaf ⟨0, 1, 1⟩ q7)
                                          have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (g j.a)) q23 q24
                                          have q26 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                          have q27 := Cash.Proof.both _ _ _ _ _ _ _ q26 q16 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                          have q28 := @Cash.Proof.cLeaf ℝ q4 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q29 := Cash.Proof.both _ _ _ _ _ _ _ q22 q28 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                          have q30 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q25 q27) q29
                                          have q31 := @Cash.Proof.aLeaf ℝ q4 q7 (⟨1, 0, 3⟩) (⟨0, 1, 1⟩) (⟨0, 1, 3⟩) rfl
                                          have q32 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨0, 1, 3⟩ q7)
                                          have q33 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q14 q17) q30 (Cash.Proof.both _ _ _ _ _ _ _ q31 q28 q32)
                                          have q35 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                          have q36 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
                                          have q37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 ε) q35 q36
                                          have q38 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q37 he
                                          have q39 := Cash.Proof.hmul _ _ _ _ _ q38 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 3⟩) rfl) q8
                                          have q41 := fun (q1 : ¬-(g j.a - ε / 4) < -(g j.a - ε / 2)) => have q34 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q33 (Cash.Proof.negLT _ _ _ q1) :);
                                            have q40 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q34 q39 q15 :); (Cash.Proof.hfalse q40 :)
                                          exact Classical.byContradiction q41)))
  filter_upwards [this] with M hm hM
  exact via_mesh hM h.cell hi m fun j hj =>
    ⟨t j,fun k hk => by unfold t; (set_option backward.isDefEq.respectTransparency false in
                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                   have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                   let q5 := Cash.Proof.pre ε 1 Cash.Proof.eps
                                   have q6 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                                   have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ε) q4 q6
                                   have q8 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 he
                                   have q9 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                   have q10 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q9
                                   have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
                                   have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ε) q10 q11
                                   have q13 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                   have q14 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 ε 2) q12) q13
                                   let q15 := Cash.Proof.pre (g j.a) 1 Cash.Proof.eps
                                   let q16 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
                                   let q17 := Cash.Proof.leaf ⟨0, 1, 1⟩ q5
                                   have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (g j.a)) q14 (@Cash.Proof.ajs ℝ q3 q16 q17)
                                   have q19 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                   have q20 := @Cash.Proof.cLeaf ℝ q3 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q21 := Cash.Proof.both _ _ _ _ _ _ _ q19 q20 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                   have q22 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 ε) q22
                                   have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (g (WithLp.fst k))) q23 (@Cash.Proof.aj ℝ _ _ _)
                                   have q25 := @Cash.Proof.aLeaf ℝ q3 q5 (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                   let q26 := Cash.Proof.pre (g (WithLp.fst k)) 1 Cash.Proof.eps
                                   have q27 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) q17
                                   have q28 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) q17) (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
                                   have q29 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q25 q27) q28
                                   have q30 := Cash.Proof.normSub _ _ _ _ _ q24 (Cash.Proof.normNeg _ _ _ q18 q21) q29
                                   have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q3 q15) rfl
                                   have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q26) rfl
                                   have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
                                   have q35 := Cash.Proof.mulL _ _ _ _ _ _ q33 q34 (@Cash.Proof.aj ℝ _ _ _)
                                   have q36 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ q26) (Cash.Proof.leaf ⟨0, 2, 0⟩ q5)) (Cash.Proof.leaf ⟨0, 4, 0⟩ q15)
                                   have q38 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                   have q39 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                   have q40 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 4) q39
                                   have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
                                   have q42 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ε) q40 q41
                                   let q43 := g (WithLp.fst k) - g j.a
                                   let q44 := Cash.Proof.pre |q43| 1 Cash.Proof.eps
                                   have q45 := @Cash.Proof.cLeaf ℝ q3 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q46 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (|q43|)) q45
                                   have q47 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 3⟩ q5) (Cash.Proof.leaf ⟨0, 1, 0⟩ q44)
                                   have q48 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 ε 4) q42) q46 q47
                                   have q49 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q48 (osc _ hj _ hk)
                                   have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
                                   have q51 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q3 q44) (@Eq.refl Bool true)
                                   have q52 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨0, 4, 0⟩ q44)
                                   have q53 := Cash.Proof.hmul _ _ _ _ _ q49 (@Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q50 q51 q52)
                                   have q54 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (g j.a)) q20
                                   have q55 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (g (WithLp.fst k))) q54 (@Cash.Proof.aj ℝ _ _ _)
                                   have q56 := @Cash.Proof.cLeaf ℝ q3 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q57 := @Cash.Proof.cLeaf ℝ q3 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q58 := Cash.Proof.both _ _ _ _ _ _ _ q56 q57 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                   let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
                                   have q60 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q26) (Cash.Proof.node q16 q59)
                                   have q61 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q59 q16) q60
                                   have q62 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (|q43|)) (Cash.Proof.normNeg _ _ _ q55 q58) q61
                                   have q63 := And.left (And.right (@Cash.Rules.abs_rule ℝ q3 q43))
                                   have q64 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q62 q63
                                   have q65 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q3 q26) rfl
                                   have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q15) rfl
                                   have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q44) rfl
                                   let q68 := Cash.Proof.leaf ⟨4, 0, 0⟩ q44
                                   have q69 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨4, 0, 0⟩ q15) q68
                                   have q70 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 4, 0⟩ q26) (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ q15) q68)
                                   have q71 := Cash.Proof.mulL _ _ _ _ _ _ q65 (Cash.Proof.mulL _ _ _ _ _ _ q66 q67 q69) q70
                                   have q72 := Cash.Proof.hmul _ _ _ _ _ q64 (@Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl) q71
                                   have q73 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q53 q72 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.right1 ℝ _ _ q68 _ _ _
                                     (@Cash.Proof.cLeaf ℝ _ q44 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                   have q74 := @Cash.Proof.cLeaf ℝ q3 q15 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                   have q75 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                   have q76 := @Cash.Proof.cLeaf ℝ q3 q26 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                   have q77 := @Cash.Proof.aLeaf ℝ q3 q5 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q78 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                   have q79 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q76 q77 q78) q74 q75
                                   have q82 := fun (q1 : ¬g (WithLp.fst k) - ε ≤ g j.a - ε / 2) => have q31 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q30 (Cash.Proof.negLE _ _ _ q1) :); have q37 := (Cash.Proof.hmul _ _ _ _ _ q31
                                     (@Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q35 q32 q36) :); have q80 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q37 q73 q79 :);
                                     have q81 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q80 q22 :); (Cash.Proof.hfalse q81 :)
                                   exact Classical.byContradiction q82), (hm j hj).le⟩

lemma le_exp_slack {a b : ℝ} (h : ∀ ε : ℝ, 0 < ε → a ≤ exp (-(b-ε))) :
    a ≤ exp (-b) := by
  have t : Tendsto (fun ε => exp (-(b-ε))) (𝓝[>] 0) (𝓝 (exp (-b))) :=
    by simpa [ContinuousWithinAt] using ((show Continuous (fun ε => exp (-(b-ε))) by fun_prop).continuousWithinAt
      (s:=Ioi 0) (x:=0))
  exact ge_of_tendsto t (eventually_nhdsWithin_of_forall h)

lemma via_mesh_slab {α : Type} {N : Word S L α → ℝ} (R : Realizable.{1} N)
    {w : Word S L α} {g : ℝ → ℝ} {i T δ} (m : Mesh F i T δ)
    (ok : ∀ j ∈ T, ∃ t, (∀ r ∈ Ioo j.a j.b, g r ≤ t) ∧
      N (w.cut F (F.slab j) (F.slab_cell j)) ≤ exp (-t)) :
    Meets N w F (F.slab i) g := by
  apply via_mesh R (F.slab_cell i) subset_rfl m
  intro j hj
  obtain ⟨t,a,b⟩ := ok j hj
  refine ⟨t,fun k hk => a _ hk.2, ?_⟩
  have sub : F.slab j ⊆ F.slab i :=
    fun _ hk => Ioo_subset_Ioo (m.tiny j hj).1 (m.tiny j hj).2.1 hk
  simpa only [inter_eq_self_of_subset_right sub] using b

/-- Recover a full meets property from slabs. -/
lemma via_slabs {α : Type} {N : Word S L α → ℝ} (R : Realizable.{1} N)
    {w : Word S L α} {g : ℝ → ℝ} (hg : Continuous g)
    (i : Band) (h : Slabs N w F i.a i.b g) :
    Meets N w F (F.slab i) g := by
  intro V sub v b hb
  apply le_exp_slack
  intro ε he
  suffices h : Meets N w F (F.slab i) (fun r => g r - ε) from
    h V sub v _ fun k hk => sub_le_sub_right (hb k hk) _
  obtain ⟨δ,hδ,mod⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a:=i.a) (b:=i.b)).uniformContinuousOn_of_continuous hg.continuousOn)
    (ε/2) (by (set_option backward.isDefEq.respectTransparency false in
               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
               let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
               have q4 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
               have q5 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q4
               let q6 := Cash.Proof.pre ε 1 Cash.Proof.eps
               have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
               have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ε) q5 q7
               have q9 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
               have q10 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 ε 2) q8) q9
               have q11 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 1⟩ q6)
               have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q10 q11
               have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
               have q15 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
               have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ε) q14 q15
               have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 he
               have q18 := Cash.Proof.hmul _ _ _ _ _ q17 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q7
               have q19 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
               have q21 := fun (q1 : ¬ε / 2 > 0) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (Cash.Proof.negLT _ _ _ q1) :); have q20 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q13 q18 q19 :);
                 (Cash.Proof.hfalse q20 :)
               exact Classical.byContradiction q21))
  obtain ⟨T,m⟩ := mesh F i hδ
  apply via_mesh_slab R m
  intro j hj
  obtain ⟨a,b,d⟩ := m.tiny j hj
  have osc (r) (hr : r ∈ Ioo j.a j.b) : |g r - g j.a| < ε/2 := by
    apply mod _ (Ioo_subset_Icc_self (Ioo_subset_Ioo a b hr)) _ ⟨a,j.lt.le.trans b⟩
    rw [Real.dist_eq]; (set_option backward.isDefEq.respectTransparency false in
                        let q2 := r - j.a
                        let q3 := |q2|
                        let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                        let q6 := Cash.Proof.pre j.a 1 Cash.Proof.eps
                        have q7 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 j.a) q7
                        let q9 := Cash.Proof.pre r 1 Cash.Proof.eps
                        let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                        let q11 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                        have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 r) q8 (@Cash.Proof.ajs ℝ q5 q10 q11)
                        have q13 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q13
                        let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)
                        let q16 := Cash.Proof.node q11 q15
                        have q17 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q11 q15) (@Cash.Proof.aj ℝ q5 q16 q10)
                        have q19 := fun (q4 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q12 q14 q17) q4
                        have q21 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q22 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q23 := Cash.Proof.both _ _ _ _ _ _ _ q21 q22 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                        let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                        let q25 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                        have q26 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q24 q15) q25
                        have q27 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q24 q15) q26
                        have q28 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q12 q23) q14 q27
                        have q30 := fun (q20 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q28 q20
                        have q31 := And.right (And.right (@Cash.Rules.abs_rule ℝ q5 q2))
                        have q33 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre δ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 δ) q33
                        have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q34 (@Cash.Proof.aj ℝ _ _ _)
                        let q37 := Cash.Proof.pre j.b 1 Cash.Proof.eps
                        have q38 := @Cash.Proof.cLeaf ℝ q5 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q39 := Cash.Proof.both _ _ _ _ _ _ _ q21 q38 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                        have q40 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q11 _ (@Cash.Proof.normAtom ℝ _ _) q8 (@Cash.Proof.ajs ℝ _ _ q11)) q39
                        let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre δ 1 Cash.Proof.eps)
                        have q42 := @Cash.Proof.aj ℝ q5 q41 (Cash.Proof.leaf ⟨0, 1, 0⟩ q37)
                        have q43 := @Cash.Proof.aj ℝ q5 q24 (Cash.Proof.node q41 (Cash.Proof.leaf ⟨0, 1, 0⟩ q37))
                        have q44 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 δ) q40 (Cash.Proof.right1 _ _ _ _ _ q42 q43)
                        have q45 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q44 d
                        have q46 := @Cash.Proof.cLeaf ℝ q5 q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q47 := Cash.Proof.right1 _ _ _ _ _ q46 (@Cash.Proof.azr ℝ q5 q25)
                        have q48 := Cash.Proof.left1 _ _ _ _ _ q47 (@Cash.Proof.aj ℝ q5 q41 q25)
                        have q49 := @Cash.Proof.aj ℝ q5 q24 (Cash.Proof.node q41 q25)
                        have q50 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ r _ q25 _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ r q10 q25 (@Cash.Proof.normAtom ℝ q5 r) q22)
                          (@Cash.Proof.ajs ℝ _ _ q25)) (And.right hr)
                        have q51 := Cash.Proof.hadd _ _ _ _ _ q45 q50 (Cash.Proof.left1 _ _ _ _ _ q48 q49)
                        have q56 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (And.left hr)
                        have q57 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                        have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q9) rfl
                        have q59 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ q6) (Cash.Proof.leaf ⟨2, 0, 0⟩ q9)
                        have q60 := Cash.Proof.hmul _ _ _ _ _ q56 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q57 q58 q59)
                        have q61 := @Cash.Proof.aLeaf ℝ q5 q9 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q62 := @Cash.Proof.aj ℝ q5 q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q37)
                        have q63 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ q6) (Cash.Proof.node q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q37))
                        have q64 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q61 q62) q63
                        have q65 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q60 q50 q64
                        have q66 := @Cash.Proof.aLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q67 := Cash.Proof.right1 _ _ _ _ _ q46 (@Cash.Proof.azr ℝ q5 q10)
                        have q68 := Cash.Proof.left1 _ _ _ _ _ q67 (@Cash.Proof.aj ℝ q5 q41 q10)
                        have q69 := @Cash.Proof.aj ℝ q5 q11 (Cash.Proof.node q41 q10)
                        have q70 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q45 q65 (Cash.Proof.both _ _ _ _ _ _ _ q66 q68 q69)
                        have q73 := fun (q1 : ¬q3 < δ) => have q36 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q35 (Cash.Proof.negLT _ _ _ q1) :); have q52 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q36 q51
                          (@Cash.Proof.both ℝ _ _ _ q24 _ _ q25 _ (@Cash.Proof.ajs ℝ _ _ q24) (@Cash.Proof.right0 ℝ _ q41 q25 _ _ q25 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ q25)) (@Cash.Proof.aj ℝ _ _ q25)) :);
                          have q54 := (fun (q32 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q16 q10)) => have q53 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q32 q52 (@Cash.Proof.both ℝ _ q16 q10 _ q25 _ _ _
                          (@Cash.Proof.both ℝ _ q11 q15 q24 _ _ _ _ q21 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) q22 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q53 :) :);
                          have q55 := (Or.resolve_left (Or.imp q19 q30 (And.right q31)) q54 :); have q71 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q36 q70 (@Cash.Proof.both ℝ _ _ _ q11 _ _ q10 _ (@Cash.Proof.ajs ℝ _ _ q11)
                          (@Cash.Proof.right0 ℝ _ q41 q10 _ _ q10 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ q10)) (@Cash.Proof.aj ℝ _ _ q10)) :); have q72 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q55 q71
                          (@Cash.Proof.both ℝ _ _ q25 _ q10 _ _ _ (@Cash.Proof.both ℝ _ q24 q15 q11 _ _ _ _ q7 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q9 _ _ rfl)
                          (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q72 :)
                        exact Classical.byContradiction q73)
  exact ⟨g j.a - ε/2,fun r hr => by (set_option backward.isDefEq.respectTransparency false in
                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                     let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                     let q4 := |g r - g j.a|
                                     have q5 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (g r) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     let q6 := Cash.Proof.pre (g j.a) 1 Cash.Proof.eps
                                     have q7 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q8 := Cash.Proof.both _ _ _ _ _ _ _ q5 q7 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                     have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
                                       (@Cash.Proof.aj ℝ _ _ _)) q8
                                     have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q4) q9 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                     have q11 := And.right (@Cash.Rules.abs_rule ℝ q3 (g r - g j.a))
                                     have q12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 (And.left q11)
                                     have q13 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                     have q14 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q13
                                     let q15 := Cash.Proof.pre ε 1 Cash.Proof.eps
                                     have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q15) rfl
                                     have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ε) q14 q16
                                     have q18 := @Cash.Proof.cLeaf ℝ q3 q15 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                     have q19 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 ε 2) q17) q18
                                     let q20 := Cash.Proof.leaf ⟨0, 1, 1⟩ q15
                                     have q21 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) q20
                                     have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (g j.a)) q19 q21
                                     have q23 := @Cash.Proof.cLeaf ℝ q3 q15 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                     have q24 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q25 := Cash.Proof.both _ _ _ _ _ _ _ q23 q24 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                     have q26 := @Cash.Proof.cLeaf ℝ q3 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 ε) q26
                                     let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (g r) 1 Cash.Proof.eps)
                                     have q29 := @Cash.Proof.aj ℝ q3 q28 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
                                     have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (g r)) q27 q29
                                     have q31 := @Cash.Proof.aLeaf ℝ q3 q15 (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                     have q32 := Cash.Proof.left1 _ _ _ _ _ q31 (@Cash.Proof.aj ℝ q3 q28 q20)
                                     have q33 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q28 q20) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                                     have q34 := Cash.Proof.normSub _ _ _ _ _ q30 (Cash.Proof.normNeg _ _ _ q22 q25) (Cash.Proof.right0 _ _ _ _ _ q32 q33)
                                     have q36 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q4) q36
                                     have q38 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 1⟩ q15) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps))
                                     have q39 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 ε 2) q17) q37 q38
                                     have q40 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q39 (osc _ hr)
                                     have q43 := fun (q1 : ¬g r - ε ≤ g j.a - ε / 2) => have q35 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q34 (Cash.Proof.negLE _ _ _ q1) :); have q41 := (Cash.Proof.hadd _ _ _ _ _ q35 q40
                                       (@Cash.Proof.both ℝ _ _ _ _ _ q28 _ _ (@Cash.Proof.left1 ℝ _ q28 q20 _ _ q28 q23 (@Cash.Proof.azr ℝ _ q28)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ q28 _)) :);
                                       have q42 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q12 q41 (@Cash.Proof.both ℝ _ _ _ q28 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q24 q36
                                       (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q42 :)
                                     exact Classical.byContradiction q43), h j a b _ fun r hr => by (set_option backward.isDefEq.respectTransparency false in
                                                                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                     let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                                     let q4 := Cash.Proof.pre (g j.a) 1 Cash.Proof.eps
                                                                                                     have q5 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                     have q6 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (g r) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                     have q7 := Cash.Proof.both _ _ _ _ _ _ _ q5 q6 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                                     have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                                                       (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) q7
                                                                                                     have q9 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                     have q10 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (g r) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                     have q11 := Cash.Proof.both _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                                     have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (|g r - g j.a|)) (Cash.Proof.normNeg _ _ _ q8 q11)
                                                                                                       (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                                                                     have q13 := And.right (@Cash.Rules.abs_rule ℝ q3 (g r - g j.a))
                                                                                                     have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (And.left (And.right q13))
                                                                                                     have q15 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                                     have q16 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q15
                                                                                                     have q17 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre ε 1 Cash.Proof.eps)
                                                                                                     have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q17 rfl
                                                                                                     have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ε) q16 q18
                                                                                                     have q20 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre ε 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                                                                     have q21 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 ε 2) q19) q20
                                                                                                     have q22 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
                                                                                                     have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (g j.a)) q21 q22
                                                                                                     have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (g r)) q6
                                                                                                     have q25 := Cash.Proof.normSub _ _ _ _ _ q23 q24 (@Cash.Proof.aj ℝ _ _ _)
                                                                                                     have q27 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre |g r - g j.a| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                     have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (|g r - g j.a|)) q27
                                                                                                     have q29 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                                                       (Cash.Proof.pre |g r - g j.a| 1 Cash.Proof.eps))
                                                                                                     have q30 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 ε 2) q19) q28 q29
                                                                                                     have q31 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q30 (osc _ hr)
                                                                                                     have q34 := fun (q1 : ¬g j.a - ε / 2 ≤ g r) => have q26 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 (Cash.Proof.negLE _ _ _ q1) :);
                                                                                                       have q32 := (Cash.Proof.hadd _ _ _ _ _ q26 q31 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                                                                       (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                                                                       have q33 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q14 q32 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q5
                                                                                                       (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q6 q27 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :);
                                                                                                       (Cash.Proof.hfalse q33 :)
                                                                                                     exact Classical.byContradiction q34)⟩

omit [NormedField L] in
lemma to_slabs {α : Type} {N : Word S L α → ℝ}
    {w : Word S L α} {g : ℝ → ℝ} {i : Band} (h : Meets N w F (F.slab i) g) :
    Slabs N w F i.a i.b g :=
  fun _ a b t ht => h _ (fun _ hk => Ioo_subset_Ioo a b hk) _ t fun _ hk => ht _ hk

end OAI.NumberTheory.RankCircuits.Virtual
