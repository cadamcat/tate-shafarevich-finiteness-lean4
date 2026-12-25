-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Analytic.Local
public import OAI.NumberTheory.RankCircuits.Analytic.Calibration
public import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

variable {K : Type} [Field K] [NumberField K] {I α : Type}

abbrev coord :=
  (RingOfIntegers.basis K).equivFun

/-- Divide each coordinate by q. -/
def high (q : ℕ) (x : 𝓞 K) :=
  coord.symm fun i => coord x i / q

/-- Remainder in each coordinate. -/
def low (q : ℕ) (x : 𝓞 K) :=
  coord.symm fun i => coord x i % q

lemma high_low (q : ℕ) (x : 𝓞 K) : low q x + q • high q x = x := by
  apply coord.injective
  rw [map_add, map_nsmul, high, low, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  ext i
  exact Int.emod_add_mul_ediv ..


lemma mod_iff {x y : 𝓞 K} {q : ℕ} :
    Local.mod q x = Local.mod q y ↔ ∀ i, coord x i ≡ coord y i [ZMOD q] :=
  funext_iff.trans (forall_congr' fun _ => ZMod.intCast_eq_intCast_iff ..)

lemma mod_mul {x y : 𝓞 K} {q r : ℕ} (cp : q.Coprime r)
    (h : Local.mod q x = Local.mod q y)
    (k : Local.mod r x = Local.mod r y) :
    Local.mod (q*r) x = Local.mod (q*r) y := by
  rw [mod_iff] at *
  rw [Nat.cast_mul]
  exact fun i => (Int.modEq_and_modEq_iff_modEq_mul (by simpa)).mp ⟨h i, k i⟩

lemma low_eq {x y : 𝓞 K} {q : ℕ} (h : Local.mod q x = Local.mod q y) :
    low q x = low q y :=
  congrArg coord.symm (funext (mod_iff.mp h))

lemma recover {x y : 𝓞 K} {q : ℕ} (h : Local.mod q x = Local.mod q y)
    (g : high q x = high q y) : x = y :=
  (high_low q x).symm.trans <| by rw [low_eq h, g, high_low]

lemma low_finite (q : ℕ) (hq : 0 < q) : (Set.range (low (K := K) q)).Finite := by
  have : NeZero q := ⟨hq.ne'⟩
  have h : Function.FactorsThrough (low (K := K) q) (Local.mod q) :=
    fun _ _ => low_eq
  rw [← Function.FactorsThrough.extend_comp (fun _ => (0 : 𝓞 K)) h]
  exact (Set.finite_range _).subset (Set.range_comp_subset_range ..)

/-- Uniform bound for remainder and lattice errors at fixed modulus. -/
def Safe (K : Type) [Field K] [NumberField K] (q : ℕ) (T : ℝ) : Prop :=
  0 < q ∧ ∀ (σ : Arch K) x, 2 * (|har σ (low q x)| + q * HR.rad K) ≤ T

lemma safe_exists {q : ℕ} (hq : 0 < q) : ∃ T, Safe K q T := by
  obtain ⟨T,hT⟩ := (((Set.finite_univ (α := Arch K)).prod
    (low_finite (K := K) q hq)).image
      (fun z => 2 * (|har z.1 z.2| + q * HR.rad K))).bddAbove
  exact ⟨T,hq,fun σ x => hT ⟨⟨σ,_⟩,⟨trivial,⟨x,rfl⟩⟩,rfl⟩⟩

variable {q : ℕ} {T : ℝ}

lemma Safe.nn (h : Safe K q T) : 0 ≤ T := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1 qqi2
   let qq2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have qq3 := @Embeddings.instNonemptyRingHom _ _ _ _ Complex.instCharZero qqi2 Complex.isAlgClosed
   let qq4 := DFunLike.coe (F := 𝓞 K →+ ℝ) (β := fun (x : 𝓞 K) => ℝ) (har Classical.ofNonempty) (low q (OfNat.ofNat (nat_lit 0)))
   have qq5 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left
     (@Cash.Rules.abs_rule ℝ qq2 qq4))
   have qq6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq2) (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
   have qq7 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast q) 1 Cash.Proof.eps))
   have qq8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (Nat.cast q)) qq6 qq7
   have qq9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq8 (@Cash.Rules.natNonneg ℝ qq2 q)
   have qq10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq2) (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
   have qq11 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps))
   have qq12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (HR.rad K)) qq10 qq11
   have qq13 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq12 (@HR.rad_pos _ _ qqi2)
   have qq14 := @Cash.Proof.epsL ℝ qq2 (Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps)
   have qq15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast q) _ _ _ 1 qq14) rfl
   let qq16 := |qq4|
   have qq17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (Nat.cast q)) (@Cash.Proof.normAtom ℝ qq2 (HR.rad K)) qq15
   let qq18 := Cash.Proof.pre qq16 (nat_lit 1) Cash.Proof.eps
   let qq19 := Cash.Proof.pre (Nat.cast q) 1 (Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps)
   have qq20 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq18) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq19)
   have qq21 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 qq16) qq17 qq20
   have qq22 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq2 qq18) (@Eq.refl Bool true)
   have qq23 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq2 qq19) rfl
   let qq24 := Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } qq18
   let qq25 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq19
   have qq26 := Cash.Proof.mulR _ _ _ _ _ _ qq22 qq23 (@Cash.Proof.aj ℝ qq2 qq24 qq25)
   have qq27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq2 2) qq21 qq26
   have qq28 := @Cash.Proof.cLeaf ℝ qq2 qq18 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq29 := @Cash.Proof.cLeaf ℝ qq2 qq19 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq30 := @Cash.Proof.both ℝ _ qq24 qq25 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq18) (Cash.Proof.leaf ⟨0, 2, 0⟩ qq19) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq28 qq29 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
   have qq31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 T) (Cash.Proof.normNeg _ _ _ qq27 qq30) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have qq32 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq31 (@And.right _ _ h _ _)
   have qq33 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq2 qq18) (@Eq.refl Bool true)
   have qq34 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq2 qq19) rfl
   have qq35 := @Cash.Proof.epsR ℝ qq2 (Cash.Proof.pre T 1 Cash.Proof.eps)
   have qq36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq35 rfl
   have qq37 := Cash.Proof.mulL _ _ _ _ _ _ qq34 qq36 (@Cash.Proof.aj ℝ _ _ _)
   have qq38 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq18) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq19) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre T 1 Cash.Proof.eps)))
   have qq39 := Cash.Proof.hmul _ _ _ _ _ qq32 (@Cash.Proof.hpos ℝ qq2 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq33 qq37 qq38)
   have qq40 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre T 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq41 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 T) qq40
   have qq42 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre T 1 Cash.Proof.eps))
   have qq43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq2) qq41 qq42
   have qq45 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq35 rfl
   have qq49 := @Cash.Proof.cLeaf ℝ qq2 qq18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq51 := fun (qq1 : ¬0 ≤ T) => have qq44 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq43 (Cash.Proof.negLE _ _ _ qq1) :); have qq46 := (Cash.Proof.hmul _ _ _ _ _ qq44 (@Cash.Proof.hpos ℝ qq2 (⟨1, 0, 1⟩) rfl) qq45 :);
     have qq47 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq39 qq46 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _))
     (@Cash.Proof.aj ℝ _ _ _)) :); have qq48 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq9 qq13 qq15) qq47 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq19 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) :); have qq50 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq5 qq48 qq49 :); (Cash.Proof.hfalse qq50 :)
   exact Classical.byContradiction qq51)

lemma scale_guard (w T : ℝ) : exp w + T ≤ exp (w + T * exp (-w)) := by
  rw [exp_add]
  have := add_one_le_exp (T * exp (-w))
  rw [exp_neg] at *
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := rexp (T * (rexp w)⁻¹)
   let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q5 := Cash.Proof.pre (rexp w) 1 Cash.Proof.eps
   have q6 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp w)) q6
   let q8 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
   have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q7 (@Cash.Proof.azl ℝ q4 q8)
   have q11 := fun (q3 : rexp w = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q9 q3
   have q13 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp w)) (@Cash.Proof.normAtom ℝ q4 (rexp w)) (@Cash.Proof.normAtom ℝ q4 ((rexp w)⁻¹))
   let q14 := Cash.Proof.pre (rexp w)⁻¹ 1 Cash.Proof.eps
   have q15 := Cash.Proof.preL (rexp w) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q14)
   have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
   have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp w)) q13 q16
   have q18 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (rexp w) 1 q14) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (Cash.Proof.normNeg _ _ _ q17 q18) (@Cash.Proof.aj ℝ _ _ _)
   have q21 := fun (q12 : rexp w * (rexp w)⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q19 q12
   have q22 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 (rexp w)))
   have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q25 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
   have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp w)) q24 q25
   have q27 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q26 (exp_pos w)
   have q28 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q30 := fun (q23 : Cash.Proof.Holds Cash.Proof.Kind.eq q8) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q23 q27 q28)
   have q31 := Or.resolve_left (Or.imp q11 q21 (And.right (And.right q22))) q30
   have q32 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q14)
   have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (rexp w) _ _ _ 1 q32) (@Eq.refl Bool true)
   let q34 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q34) (@Eq.refl Bool true)
   let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ q34
   let q37 := Cash.Proof.pre (rexp w) 1 (Cash.Proof.pre q2 1 q14)
   let q38 := Cash.Proof.leaf ⟨0, 1, 0⟩ q37
   have q39 := Cash.Proof.mulL _ _ _ _ _ _ q35 q33 (@Cash.Proof.ajs ℝ q4 q36 q38)
   have q40 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q37) (@Eq.refl Bool true)
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q34) (@Eq.refl Bool true)
   have q42 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q37) (Cash.Proof.leaf ⟨0, 1, 0⟩ q34)
   have q43 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q31 q39) (Cash.Proof.mulL _ _ _ _ _ _ q40 q41 q42)
   have q44 := Cash.Proof.preL (rexp w) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q34)
   have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 (@Eq.refl Bool true)
   have q46 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp w)) (@Cash.Proof.normAtom ℝ q4 q2) q45
   have q47 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (rexp w) 1 q34) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q48 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ T _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp w)) (@Cash.Proof.normAtom ℝ _ T) (@Cash.Proof.ajs ℝ _ _ _)) (Cash.Proof.normNeg _ _ _ q46 q47) (@Cash.Proof.left1 ℝ _ _ _ _ _ _
     (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q52 := fun (q50 : 0 < (rexp w)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ q13 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) q50
   have q55 := fun (q53 : rexp w ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 q53
   have q58 := fun (q56 : Cash.Proof.Holds Cash.Proof.Kind.ge q8) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q56 q27 q28)
   have q59 := Or.resolve_right (Or.imp q52 q55 (And.left q22)) q58
   have q60 := Cash.Proof.preL T _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q14)
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
   have q62 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q14)
   have q63 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (rexp w) _ _ _ 1 q62) (@Eq.refl Bool true)
   have q64 := @Cash.Proof.aj ℝ q4 q38 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp w) 1 q14))
   have q65 := Cash.Proof.mulL _ _ _ _ _ _ q61 (Cash.Proof.mulL _ _ _ _ _ _ q63 q16 q64) (@Cash.Proof.ajs ℝ _ _ _)
   have q67 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normMul ℝ _ T _ _ _ _ (@Cash.Proof.normAtom ℝ _ T) (@Cash.Proof.normAtom ℝ q4 ((rexp w)⁻¹)) q61) (@Cash.Proof.normOne ℝ q4) (@Cash.Proof.ajs ℝ _ _ _)
   have q68 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q69 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre T 1 q14) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q70 := Cash.Proof.both _ _ _ _ _ _ _ q68 q69 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q71 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (Cash.Proof.normNeg _ _ _ q67 q70) (@Cash.Proof.right0 ℝ _ _ _ q36 _ _ (@Cash.Proof.ajs ℝ _ q36 _) (@Cash.Proof.aj ℝ _ _ _))
   have q72 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q71 this
   have q73 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q38 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) Cash.Proof.z q38 q68 (@Cash.Proof.azl ℝ q4 q38)
   have q74 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q36 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q38) q38 (Cash.Proof.node q38 q36) q73 (@Cash.Proof.aj ℝ q4 q38 q36)
   have q75 := Cash.Proof.both _ _ _ _ _ _ _ q74 q69 (@Cash.Proof.azr ℝ q4 (Cash.Proof.node q38 q36))
   have q78 := fun (q1 : ¬rexp w + T ≤ rexp w * q2) => have q49 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q48 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q66 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _
     (Cash.Proof.hmul _ _ _ _ _ q49 q59 q65) q31 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q38 _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ q38 _) q18 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
     have q76 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q66 q72 q75 :); have q77 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q43 q76 (@Cash.Proof.both ℝ _ _ _ q38 q36 _ _ _ (@Cash.Proof.cLeaf ℝ _ q37 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.cLeaf ℝ _ q34 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q77 :)
   exact Classical.byContradiction q78)


def highs (q : ℕ) (f : α → I → 𝓞 K) (a : α) (i : I) := high q (f a i)
def mods (q : ℕ) (f : α → I → 𝓞 K) (a : α) (i : I) := Local.mod q (f a i)

lemma recover_many {f : α → I → 𝓞 K} {x y}
    (h : mods q f x = mods q f y) (g : highs q f x = highs q f y) :
    f x = f y :=
  funext fun i => recover (congrFun h i) (congrFun g i)

variable [Fintype I] [Nonempty I] [Finite α] [Nonempty α]

/-- A padded side bound in linear units paid at log-width W. -/
lemma Safe.box (h : Safe K q T) {B W : ℝ} (hw : B + T ≤ exp W)
    (f : α → I → 𝓞 K) (hf : ∀ a i σ, |har σ (f a i)| ≤ B / 2) :
    Config.rangeLog (highs q f) ≤
      Fintype.card I * (finrank ℚ K * (W - rdLog K / 2 - log q)) := by
  have hq : 0 < (q : ℝ) := by (set_option backward.isDefEq.respectTransparency false in
                               rename_i qqi1 qqi2 _ _ _ _
                               let qq2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                               let qq3 : ℝ := Cash.Proof.pre (Nat.cast q) 1 Cash.Proof.eps
                               have qq4 := @Cash.Proof.cLeaf ℝ qq2 qq3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have qq5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 (Nat.cast q)) qq4
                               have qq6 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq3)
                               have qq7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq2) qq5 qq6
                               have qq9 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                               have qq10 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ qq2) (@Cash.Proof.normOne ℝ qq2) qq9
                               have qq11 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have qq12 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ qq10 qq11
                               have qq13 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq3) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                               have qq14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (Nat.cast q)) qq12 qq13
                               have qq15 := @Cash.Proof.sendGap ℝ qq2 ℕ (Cash.embeddingNat ℝ) 0 q rfl (@And.left _ _ h)
                               have qq16 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq3)
                               have qq17 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ qq2 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ qq14 qq15) (Cash.Proof.right0 _ _ _ _ _ qq11 qq16)
                               have qq18 := @Cash.Proof.cLeaf ℝ qq2 qq3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have qq20 := fun (qq1 : @Not (@LT.lt ℝ _ 0 (Nat.cast q))) => have qq8 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq7 (Cash.Proof.negLT _ _ _ qq1) :);
                                 have qq19 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq8 qq17 qq18 :); (Cash.Proof.hfalse qq19 :)
                               exact Classical.byContradiction qq20)
  let s := exp (W - log q) - 2 * HR.rad K
  let box := HR.box (fun _ : Arch K => 0) (fun _ => s)
  have hin : ∀ a i, highs q f a i ∈ box := by
    intro a i
    refine HR.mem_box.mpr fun σ => ?_
    rw [sub_zero, highs]
    have := congrArg (har σ) (high_low q (f a i))
    rw [map_add, map_nsmul, nsmul_eq_mul] at this
    dsimp [s]
    rw [exp_sub, exp_log hq]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 qqi2 _ _ _ _
     let qq2 := DFunLike.coe (har σ) (high q (f a i))
     let qq3 := |qq2|
     have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let qq6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let qq7 : ℝ := (Nat.cast q)⁻¹
     have qq9 := fun (qq5 : 0 < qq7) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ qq7 _ _ _ _ (@Cash.Proof.normAtom ℝ _ qq7) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
       (@Cash.Proof.azr ℝ _ _)) qq5
     let qq11 : ℝ := Cash.Proof.pre (Nat.cast q) 1 Cash.Proof.eps
     have qq12 := @Cash.Proof.cLeaf ℝ qq6 qq11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq6 (Nat.cast q)) qq12
     let qq14 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq11
     have qq15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq6) qq13 (@Cash.Proof.azl ℝ qq6 qq14)
     have qq17 := fun (qq10 : @LE.le ℝ _ (Nat.cast q) 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq15 qq10
     have qq18 := And.right (@Cash.Rules.inv_rule ℝ qq6 (Nat.cast q))
     have qq20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq6) (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
     have qq21 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq11)
     have qq22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 (Nat.cast q)) qq20 qq21
     have qq23 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq22 hq
     have qq24 := @Cash.Proof.cLeaf ℝ qq6 qq11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq26 := fun (qq19 : Cash.Proof.Holds Cash.Proof.Kind.ge qq14) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq19 qq23 qq24)
     have qq27 := Or.resolve_right (Or.imp qq9 qq17 (And.left (And.right qq18))) qq26
     let qq28 := DFunLike.coe (har σ) (low q (f a i))
     have qq29 := And.left (And.right (@Cash.Rules.abs_rule ℝ qq6 qq28))
     let qq30 := Cash.Proof.pre qq28 1 Cash.Proof.eps
     have qq31 := @Cash.Proof.cLeaf ℝ qq6 qq30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq32 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq28) qq31
     let qq33 := Cash.Proof.pre |qq28| 1 Cash.Proof.eps
     let qq34 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq33
     have qq35 := @Cash.Proof.ajs ℝ qq6 qq34 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq30)
     have qq36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 (|qq28|)) qq32 qq35
     have qq37 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq36 qq29
     have qq38 := @Cash.Proof.preL ℝ _ qq7 Cash.Proof.eps qq30 qq30 1 (@Cash.Proof.epsL ℝ qq6 qq30)
     have qq39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq38 (@Eq.refl Bool true)
     have qq40 := @Cash.Proof.preL ℝ _ qq7 Cash.Proof.eps qq33 qq33 1 (@Cash.Proof.epsL ℝ qq6 qq33)
     have qq41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq40 (@Eq.refl Bool true)
     let qq42 := Cash.Proof.pre qq7 1 qq30
     let qq43 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq42
     let qq44 := Cash.Proof.pre qq7 1 qq33
     let qq45 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq44
     have qq46 := Cash.Proof.mulR _ _ _ _ _ _ qq39 qq41 (@Cash.Proof.aj ℝ qq6 qq43 qq45)
     let qq47 := DFunLike.coe (har σ) (f a i)
     let qq48 := Cash.Proof.pre qq2 1 Cash.Proof.eps
     have qq49 := Cash.Proof.preL (Nat.cast q) _ _ _ 1 (@Cash.Proof.epsL ℝ qq6 qq48)
     have qq50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq49 (@Eq.refl Bool true)
     have qq51 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 (Nat.cast q)) (@Cash.Proof.normAtom ℝ qq6 qq2) qq50
     have qq52 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq28) qq51 (@Cash.Proof.aj ℝ _ _ _)
     let qq53 := Cash.Proof.pre (Nat.cast q) 1 qq48
     have qq54 := @Cash.Proof.cLeaf ℝ qq6 qq53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq55 := Cash.Proof.both _ _ _ _ _ _ _ qq31 qq54 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
     have qq56 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq47) (Cash.Proof.normNeg _ _ _ qq52 qq55) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have qq57 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq56 this
     have qq58 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq53) (@Eq.refl Bool true)
     have qq59 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq30) (@Eq.refl Bool true)
     let qq60 := Cash.Proof.pre qq47 1 Cash.Proof.eps
     have qq61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq60) (@Eq.refl Bool true)
     let qq62 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq30
     let qq63 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq60
     have qq64 := Cash.Proof.mulL _ _ _ _ _ _ qq59 qq61 (@Cash.Proof.aj ℝ qq6 qq62 qq63)
     have qq65 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq62 qq63) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq53)
     have qq66 := Cash.Proof.heqMul _ _ _ qq57 (Cash.Proof.mulL _ _ _ _ _ _ qq64 qq58 qq65)
     have qq67 := @Cash.Proof.preR ℝ _ qq7 qq48 Cash.Proof.eps qq48 1 (@Cash.Proof.epsR ℝ qq6 qq48)
     let qq68 := Cash.Proof.pre qq7 1 Cash.Proof.eps
     have qq69 := @Cash.Proof.preL ℝ _ (Nat.cast q) qq48 qq68 (Cash.Proof.pre qq7 1 qq48) 1 qq67
     have qq70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq69 (@Eq.refl Bool true)
     have qq71 := Cash.Proof.preR qq7 _ _ _ 1 (@Cash.Proof.epsR ℝ qq6 qq30)
     have qq72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq71 rfl
     have qq73 := Cash.Proof.preR qq7 _ _ _ 1 (@Cash.Proof.epsR ℝ qq6 qq60)
     have qq74 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq73 rfl
     let qq75 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq42
     let qq76 := Cash.Proof.pre qq7 1 qq60
     let qq77 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq76
     have qq78 := Cash.Proof.mulL _ _ _ _ _ _ qq72 qq74 (@Cash.Proof.ajs ℝ qq6 qq75 qq77)
     let qq79 := Cash.Proof.pre (Nat.cast q) 1 (Cash.Proof.pre qq7 1 qq48)
     let qq80 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq79
     have qq81 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq77 qq75) qq80
     have qq82 := Cash.Proof.heqMul _ _ _ qq66 (Cash.Proof.mulL _ _ _ _ _ _ qq78 qq70 qq81)
     have qq83 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
     have qq84 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ qq6 2) qq83
     let qq85 := Cash.Proof.pre B 1 Cash.Proof.eps
     have qq86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq85) rfl
     have qq87 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 B) qq84 qq86
     let qq88 := Cash.Proof.pre |qq47| 1 Cash.Proof.eps
     have qq89 := @Cash.Proof.cLeaf ℝ qq6 qq88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq90 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq6 (|qq47|)) qq89
     have qq91 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 1⟩ qq85) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq88)
     have qq92 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ qq6 B 2) qq87) qq90 qq91
     have qq93 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq92 (hf a i σ)
     have qq94 := Cash.Proof.preL qq7 _ _ _ 1 (@Cash.Proof.epsL ℝ qq6 qq85)
     have qq95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq94 rfl
     have qq96 := @Cash.Proof.preL ℝ _ qq7 Cash.Proof.eps qq88 qq88 1 (@Cash.Proof.epsL ℝ qq6 qq88)
     have qq97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq96 (@Eq.refl Bool true)
     let qq98 := Cash.Proof.pre qq7 1 qq88
     let qq99 := Cash.Proof.pre qq7 1 qq85
     have qq100 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq98) (Cash.Proof.leaf ⟨1, 0, 1⟩ qq99)
     have qq101 := Cash.Proof.hmul _ _ _ _ _ qq27 qq93 (Cash.Proof.mulR _ _ _ _ _ _ qq97 qq95 qq100)
     let qq103 := Cash.Proof.pre qq3 1 Cash.Proof.eps
     have qq104 := @Cash.Proof.cLeaf ℝ qq6 qq103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq105 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq3) qq104
     let qq106 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq48
     let qq107 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq103
     have qq108 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq2) qq105 (@Cash.Proof.aj ℝ qq6 qq106 qq107)
     have qq110 := fun (qq102 : |qq2| = qq2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq108 qq102
     have qq112 := @Cash.Proof.cLeaf ℝ qq6 qq48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let qq113 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq48
     have qq114 := @Cash.Proof.normNeg ℝ _ qq2 qq106 qq113 (@Cash.Proof.normAtom ℝ qq6 qq2) qq112
     have qq115 := Cash.Proof.normSub _ _ _ _ _ qq114 qq105 (@Cash.Proof.aj ℝ qq6 qq113 qq107)
     have qq117 := fun (qq111 : |qq2| = -qq2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq115 qq111
     have qq118 := And.right (And.right (@Cash.Rules.abs_rule ℝ qq6 qq2))
     have qq120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq79) (@Eq.refl Bool true)
     have qq121 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq76) (@Eq.refl Bool true)
     have qq122 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq42) (@Eq.refl Bool true)
     let qq123 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq76
     have qq124 := Cash.Proof.mulL _ _ _ _ _ _ qq121 qq122 (@Cash.Proof.aj ℝ qq6 qq123 qq43)
     let qq125 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq79
     have qq126 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq123 qq43) qq125
     have qq127 := Cash.Proof.heqMul _ _ _ qq82 (Cash.Proof.mulL _ _ _ _ _ _ qq124 qq120 qq126)
     have qq128 := And.left (And.right (@Cash.Rules.abs_rule ℝ qq6 qq47))
     have qq129 := @Cash.Proof.cLeaf ℝ qq6 qq60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq130 := @Cash.Proof.normNeg ℝ _ qq47 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq60) qq63 (@Cash.Proof.normAtom ℝ qq6 qq47) qq129
     let qq131 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq88
     have qq132 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 (|qq47|)) qq130 (@Cash.Proof.aj ℝ qq6 qq131 qq63)
     have qq133 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq132 qq128
     have qq134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq96 rfl
     have qq135 := @Cash.Proof.preL ℝ _ qq7 Cash.Proof.eps qq60 qq60 1 (@Cash.Proof.epsL ℝ qq6 qq60)
     have qq136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq135 (@Eq.refl Bool true)
     let qq137 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq98
     have qq138 := Cash.Proof.mulR _ _ _ _ _ _ qq134 qq136 (@Cash.Proof.ajs ℝ qq6 qq137 qq77)
     have qq139 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq101 (Cash.Proof.hmul _ _ _ _ _ qq27 qq133 qq138) (@Cash.Proof.left0 ℝ _ _ _ _ qq77 _ (@Cash.Proof.right1 ℝ _ qq77 qq137 _ _ qq77
       (@Cash.Proof.cLeaf ℝ _ qq98 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ qq77)) (@Cash.Proof.aj ℝ _ qq77 _))
     have qq140 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq127 qq139 (@Cash.Proof.both ℝ _ _ qq125 qq77 _ qq43 _ _ (@Cash.Proof.left0 ℝ _ qq123 qq43 qq77 _ qq43 (@Cash.Proof.cLeaf ℝ _ qq76 _ _ (@Eq.refl Bool true))
       (@Cash.Proof.azl ℝ _ qq43)) (@Cash.Proof.aj ℝ _ qq125 _) (@Cash.Proof.aj ℝ _ qq43 _))
     have qq141 := And.right (And.right (@Cash.Rules.abs_rule ℝ qq6 qq28))
     have qq142 := @Cash.Proof.cLeaf ℝ qq6 qq30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq143 := @Cash.Proof.normNeg ℝ _ (-qq28) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq30) qq62 qq32 qq142
     have qq144 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 (|qq28|)) qq143 (@Cash.Proof.ajs ℝ qq6 qq34 qq62)
     have qq145 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq144 (And.left qq141)
     have qq146 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq38 rfl
     have qq147 := @Cash.Proof.mulR ℝ _ qq62 qq34 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq68) qq75 qq45 (Cash.Proof.node qq75 qq45) qq146 qq41 (@Cash.Proof.aj ℝ qq6 qq75 qq45)
     let qq148 := Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps
     have qq149 := Cash.Proof.preL (Nat.cast q) _ _ _ 1 (@Cash.Proof.epsL ℝ qq6 qq148)
     have qq150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq149 rfl
     have qq151 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 (Nat.cast q)) (@Cash.Proof.normAtom ℝ qq6 (HR.rad K)) qq150
     have qq152 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 (|qq28|)) qq151 (@Cash.Proof.aj ℝ _ qq34 _)
     have qq153 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 qq33) rfl
     let qq154 := Cash.Proof.pre (Nat.cast q) 1 qq148
     have qq155 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 qq154) rfl
     have qq156 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq33) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq154)
     have qq157 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq6 2) qq152 (Cash.Proof.mulR _ _ _ _ _ _ qq153 qq155 qq156)
     have qq158 := @Cash.Proof.cLeaf ℝ qq6 qq33 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have qq159 := @Cash.Proof.cLeaf ℝ qq6 qq154 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have qq160 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨2, 0, 0⟩ qq33) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq154) (Cash.Proof.leaf ⟨0, 2, 0⟩ qq33) (Cash.Proof.leaf ⟨0, 2, 0⟩ qq154) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq158 qq159
       (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
     have qq161 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 T) (Cash.Proof.normNeg _ _ _ qq157 qq160) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have qq162 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq161 (@And.right _ _ h σ _)
     have qq163 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq33) (@Eq.refl Bool true)
     have qq164 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq154) rfl
     let qq165 := Cash.Proof.pre T 1 Cash.Proof.eps
     have qq166 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq165) rfl
     have qq167 := Cash.Proof.mulL _ _ _ _ _ _ qq164 qq166 (@Cash.Proof.aj ℝ _ _ _)
     have qq168 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq33) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq154) (Cash.Proof.leaf ⟨1, 0, 1⟩ qq165))
     have qq169 := Cash.Proof.hmul _ _ _ _ _ qq162 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq163 qq167 qq168)
     have qq170 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq40 rfl
     have qq171 := Cash.Proof.preL qq7 _ _ _ 1 (@Cash.Proof.epsL ℝ qq6 qq165)
     have qq172 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq171 rfl
     have qq173 := Cash.Proof.preL qq7 _ _ _ 1 (@Cash.Proof.epsL ℝ qq6 qq148)
     have qq174 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (Nat.cast q) _ _ _ 1 qq173) (@Eq.refl Bool true)
     let qq175 := Cash.Proof.pre (Nat.cast q) 1 (Cash.Proof.pre qq7 1 qq148)
     let qq176 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq175
     let qq177 := Cash.Proof.pre qq7 1 qq165
     let qq178 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq177
     have qq179 := Cash.Proof.mulR _ _ _ _ _ _ qq174 qq172 (@Cash.Proof.ajs ℝ qq6 qq176 qq178)
     let qq180 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq44
     have qq181 := @Cash.Proof.aj ℝ qq6 qq180 (Cash.Proof.node qq178 qq176)
     have qq182 := Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ qq27 qq169 (Cash.Proof.mulR _ _ _ _ _ _ qq170 qq179 qq181)
     have qq183 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq27 qq145 qq147) qq182 (@Cash.Proof.left1 ℝ _ qq75 qq45 _ _ _ (@Cash.Proof.right0 ℝ _ qq180 _ qq45 _ _
       (@Cash.Proof.cLeaf ℝ _ qq44 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ qq75 _))
     have qq186 := fun (qq184 : @Eq ℝ (Nat.cast q) 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq15 qq184
     have qq188 := Cash.Proof.preL (Nat.cast q) _ _ _ 1 (@Cash.Proof.epsL ℝ qq6 qq68)
     have qq189 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq188 rfl
     have qq190 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 (Nat.cast q)) (@Cash.Proof.normAtom ℝ qq6 qq7) qq189
     have qq191 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Nat.cast q) 1 qq68) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq192 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq6) (Cash.Proof.normNeg _ _ _ qq190 qq191) (@Cash.Proof.aj ℝ _ _ _)
     have qq194 := fun (qq187 : Nat.cast q * qq7 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq192 qq187
     have qq195 := Or.imp qq186 qq194 (And.right (And.right (And.right qq18)))
     have qq198 := fun (qq196 : Cash.Proof.Holds Cash.Proof.Kind.eq qq14) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq196 qq23 qq24)
     have qq199 := Cash.Proof.preB qq7 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
     have qq200 := Cash.Proof.preR (rexp W) _ _ _ 1 (Cash.Proof.preL (Nat.cast q) _ _ _ 1 qq199)
     have qq201 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq200 (@Eq.refl Bool true)
     let qq202 := Cash.Proof.pre (rexp W) 1 qq68
     have qq203 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 qq202) (@Eq.refl Bool true)
     let qq204 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq202
     let qq205 := Cash.Proof.pre (rexp W) 1 (Cash.Proof.pre (Nat.cast q) 1 (Cash.Proof.pre qq7 2 Cash.Proof.eps))
     have qq206 := @Cash.Proof.ajs ℝ qq6 qq204 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq205)
     have qq207 := Cash.Proof.heqMul _ _ _ (Or.resolve_left qq195 qq198) (Cash.Proof.mulL _ _ _ _ _ _ qq203 qq201 qq206)
     have qq208 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq205) (@Eq.refl Bool true)
     have qq209 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq202) (@Eq.refl Bool true)
     have qq210 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 1⟩ qq205) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq202)
     have qq211 := Cash.Proof.heqMul _ _ _ qq207 (Cash.Proof.mulL _ _ _ _ _ _ qq208 qq209 qq210)
     have qq212 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ qq6 qq148) rfl
     have qq213 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ qq6 qq103) (@Eq.refl Bool true)
     let qq214 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq103
     have qq215 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq148) qq214
     have qq216 := @Cash.Proof.aj ℝ qq6 qq204 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ qq148) qq214)
     have qq217 := Cash.Proof.mulR _ _ _ _ _ _ qq203 (Cash.Proof.mulR _ _ _ _ _ _ qq212 qq213 qq215) qq216
     have qq218 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL (Nat.cast q) _ _ _ 1 qq173) (@Eq.refl Bool true)
     have qq219 := Cash.Proof.preL qq7 _ _ _ 1 (@Cash.Proof.epsL ℝ qq6 qq103)
     have qq220 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL (Nat.cast q) _ _ _ 1 qq219) (@Eq.refl Bool true)
     let qq221 := Cash.Proof.pre (Nat.cast q) 1 (Cash.Proof.pre qq7 1 qq103)
     have qq222 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq175) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq221)
     have qq223 := Cash.Proof.mulR _ _ _ _ _ _ qq201 (Cash.Proof.mulR _ _ _ _ _ _ qq218 qq220 qq222) (@Cash.Proof.ajs ℝ _ _ _)
     have qq224 := Cash.Proof.mulL _ _ _ _ _ _ qq217 qq223 (@Cash.Proof.ajs ℝ _ _ _)
     have qq225 := Cash.Proof.heqMul _ _ _ (Or.resolve_left qq195 qq198) qq224
     have qq226 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq205) rfl
     have qq227 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq175) (@Eq.refl Bool true)
     have qq228 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq221) (@Eq.refl Bool true)
     let qq229 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq175
     let qq230 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq221
     have qq231 := Cash.Proof.mulL _ _ _ _ _ _ qq227 qq228 (@Cash.Proof.aj ℝ qq6 qq229 qq230)
     have qq232 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq229 qq230) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq205)
     have qq233 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq202) rfl
     have qq234 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq148) rfl
     have qq235 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq103) (@Eq.refl Bool true)
     let qq236 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq148
     let qq237 := Cash.Proof.node qq236 qq107
     have qq238 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq148) qq214 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) qq236 qq107 qq237 qq234 qq235 (@Cash.Proof.aj ℝ qq6 qq236 qq107)
     let qq239 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq202
     have qq240 := Cash.Proof.mulL _ _ _ _ _ _ qq233 qq238 (@Cash.Proof.aj ℝ qq6 qq239 qq237)
     have qq241 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq231 qq226 qq232) qq240 (@Cash.Proof.aj ℝ _ _ _)
     have qq242 := Cash.Proof.hadd _ _ _ _ _ qq211 (Cash.Proof.heqMul _ _ _ qq225 qq241) (@Cash.Proof.both ℝ _ _ _ _ _ _ qq237 _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq205 _ _ (@Eq.refl Bool true))
       (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.right0 ℝ _ qq239 qq237 _ _ qq237 (@Cash.Proof.cLeaf ℝ _ qq202 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ qq237)) (@Cash.Proof.aj ℝ _ _ qq237))
     have qq243 := @Cash.Proof.cLeaf ℝ qq6 qq175 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq244 := @Cash.Proof.right0 ℝ _ qq229 qq230 qq176 Cash.Proof.z qq230 qq243 (@Cash.Proof.azl ℝ qq6 qq230)
     let qq245 := Cash.Proof.node qq178 qq230
     have qq246 := @Cash.Proof.left1 ℝ _ qq178 qq176 (Cash.Proof.node qq229 qq230) qq230 qq245 qq244 (@Cash.Proof.aj ℝ qq6 qq178 qq230)
     have qq247 := Cash.Proof.right0 _ _ _ _ _ qq246 (@Cash.Proof.aj ℝ qq6 qq245 qq237)
     have qq248 := @Cash.Proof.aj ℝ qq6 qq75 (Cash.Proof.node qq245 qq237)
     have qq249 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq183 qq242 (Cash.Proof.left1 _ _ _ _ _ qq247 qq248)
     have qq250 := @Cash.Proof.cLeaf ℝ qq6 qq165 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq251 := @Cash.Proof.cLeaf ℝ qq6 qq85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq252 := Cash.Proof.both _ _ _ _ _ _ _ qq250 qq251 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
     have qq253 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ B T _ _ _ (@Cash.Proof.normAtom ℝ qq6 B) (@Cash.Proof.normAtom ℝ qq6 T) (@Cash.Proof.ajs ℝ _ _ _)) qq252
     have qq254 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp W) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq85)
     have qq255 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq165) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq85) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp W) 1 Cash.Proof.eps)))
     have qq256 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 (rexp W)) qq253 (Cash.Proof.right1 _ _ _ _ _ qq254 qq255)
     have qq257 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq256 hw
     have qq258 := Cash.Proof.preR qq7 _ _ _ 1 (@Cash.Proof.epsR ℝ qq6 qq165)
     have qq259 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq258 rfl
     have qq260 := Cash.Proof.preR qq7 _ _ _ 1 (@Cash.Proof.epsR ℝ qq6 qq85)
     have qq261 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq260 rfl
     have qq262 := Cash.Proof.preL (rexp W) _ _ _ 1 (@Cash.Proof.epsL ℝ qq6 qq68)
     have qq263 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq262 rfl
     let qq264 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq99
     have qq265 := Cash.Proof.mulL _ _ _ _ _ _ qq261 qq263 (@Cash.Proof.ajs ℝ qq6 qq264 qq204)
     have qq266 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq177) (Cash.Proof.node qq204 qq264)
     have qq267 := Cash.Proof.hmul _ _ _ _ _ qq257 qq27 (Cash.Proof.mulL _ _ _ _ _ _ qq259 qq265 qq266)
     have qq268 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq177) rfl
     have qq269 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq99) rfl
     have qq270 := Cash.Proof.mulL _ _ _ _ _ _ qq233 qq269 (@Cash.Proof.aj ℝ _ qq239 _)
     let qq271 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq177
     let qq272 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq99
     have qq273 := @Cash.Proof.aj ℝ qq6 qq271 (Cash.Proof.node qq239 qq272)
     have qq274 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ qq267 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq268 qq270 qq273)
     have qq275 := Cash.Proof.preL qq7 _ _ _ 1 (@Cash.Proof.epsL ℝ qq6 qq48)
     have qq276 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (Nat.cast q) _ _ _ 1 qq275) (@Eq.refl Bool true)
     have qq277 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast q) _ _ _ 1 qq219) rfl
     have qq278 := Cash.Proof.mulR _ _ _ _ _ _ qq276 qq277 (@Cash.Proof.ajs ℝ qq6 qq125 qq230)
     have qq279 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 qq48) rfl
     have qq280 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq6 qq103) rfl
     have qq281 := @Cash.Proof.mulR ℝ _ qq106 qq107 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq106 qq107 (Cash.Proof.node qq106 qq107) qq279 qq280 (@Cash.Proof.aj ℝ qq6 qq106 qq107)
     have qq282 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq106 qq230) (Cash.Proof.node qq125 qq107)
     have qq283 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq106 qq230) (@Cash.Proof.ajs ℝ qq6 qq107 qq125) qq282
     have qq284 := Cash.Proof.heqMul _ _ _ (Or.resolve_left qq195 qq198) (Cash.Proof.mulL _ _ _ _ _ _ qq281 qq278 qq283)
     have qq285 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq48) rfl
     have qq286 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq221) rfl
     let qq287 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq221
     have qq288 := Cash.Proof.mulL _ _ _ _ _ _ qq285 qq286 (@Cash.Proof.aj ℝ qq6 qq113 qq287)
     have qq289 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq79) rfl
     have qq290 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq103) rfl
     let qq291 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq103
     have qq292 := Cash.Proof.mulL _ _ _ _ _ _ qq289 qq290 (@Cash.Proof.aj ℝ qq6 qq80 qq291)
     have qq293 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq113 qq287) (Cash.Proof.node qq80 qq291)
     have qq294 := Cash.Proof.heqMul _ _ _ qq284 (Cash.Proof.mulL _ _ _ _ _ _ qq288 qq292 qq293)
     have qq295 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq274 qq294 (@Cash.Proof.both ℝ _ qq271 _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ qq113 qq287 qq271 _ _ (@Cash.Proof.aj ℝ _ qq271 qq287) (@Cash.Proof.aj ℝ _ qq113 _))
       (@Cash.Proof.both ℝ _ qq239 qq272 qq80 qq291 _ _ _ (@Cash.Proof.aj ℝ _ qq239 qq80) (@Cash.Proof.ajs ℝ _ qq272 qq291) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have qq296 := Eq.trans (@Cash.Rules.div_rule ℝ qq6 (rexp W) (Nat.cast q)) (@Cash.Proof.normMul ℝ _ _ qq7 _ _ qq204 (@Cash.Proof.normAtom ℝ qq6 (rexp W)) (@Cash.Proof.normAtom ℝ qq6 qq7) qq263)
     have qq297 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 qq148) rfl
     have qq298 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq6 2) (@Cash.Proof.normAtom ℝ qq6 (HR.rad K)) qq297
     have qq299 := @Cash.Proof.cLeaf ℝ qq6 qq148 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have qq300 := @Cash.Proof.aj ℝ qq6 qq204 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq148)
     have qq301 := Cash.Proof.normSub _ _ _ _ _ qq296 (Cash.Proof.normNeg _ _ _ qq298 qq299) qq300
     have qq302 := Cash.Proof.normMul _ _ _ _ _ qq301 qq84 (@Cash.Proof.mulL ℝ _ qq204 _ _ qq239 qq236 _ qq233 qq234 (@Cash.Proof.aj ℝ _ qq239 qq236))
     have qq303 := @Cash.Proof.cLeaf ℝ qq6 qq202 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have qq304 := @Cash.Proof.cLeaf ℝ qq6 qq148 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let qq305 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq148
     have qq306 := @Cash.Proof.both ℝ _ qq239 qq236 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq202) qq305 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq303 qq304 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
     have qq307 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ _) qq302) qq306
     have qq308 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq3) qq307 (@Cash.Proof.right1 ℝ _ _ qq305 qq291 _ _ (@Cash.Proof.ajs ℝ _ qq291 qq305) (@Cash.Proof.aj ℝ _ _ _))
     have qq310 := @Cash.Proof.left0 ℝ _ qq239 qq80 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq202) Cash.Proof.z qq80 qq303 (@Cash.Proof.azl ℝ qq6 qq80)
     have qq311 := @Cash.Proof.aLeaf ℝ qq6 qq103 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     let qq312 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq103
     have qq313 := Cash.Proof.right1 _ _ _ _ _ qq311 (@Cash.Proof.aj ℝ qq6 qq305 qq312)
     let qq314 := Cash.Proof.node qq305 qq312
     have qq315 := Cash.Proof.left0 _ _ _ _ _ qq313 (@Cash.Proof.aj ℝ qq6 qq314 qq272)
     let qq316 := Cash.Proof.node qq314 qq272
     have qq317 := Cash.Proof.both _ _ _ _ _ _ _ qq310 qq315 (@Cash.Proof.aj ℝ qq6 qq80 qq316)
     have qq318 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq113 (Cash.Proof.node qq271 qq287)) (Cash.Proof.node qq80 qq316)
     have qq320 := @Cash.Proof.aLeaf ℝ qq6 qq103 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq321 := @Cash.Proof.both ℝ _ qq236 qq107 qq305 qq312 Cash.Proof.z qq291 qq291 qq304 qq320 (@Cash.Proof.azl ℝ qq6 qq291)
     let qq322 := Cash.Proof.node qq291 qq272
     have qq323 := @Cash.Proof.right0 ℝ _ qq314 qq272 qq237 qq291 qq322 qq321 (@Cash.Proof.aj ℝ qq6 qq291 qq272)
     have qq324 := Cash.Proof.right1 _ _ _ _ _ qq323 (@Cash.Proof.aj ℝ qq6 qq80 qq322)
     have qq325 := @Cash.Proof.cLeaf ℝ qq6 qq177 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have qq326 := @Cash.Proof.cLeaf ℝ qq6 qq221 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq327 := @Cash.Proof.both ℝ _ qq178 qq230 qq271 qq287 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq325 qq326 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
     have qq328 := @Cash.Proof.right1 ℝ _ qq113 (Cash.Proof.node qq271 qq287) qq245 Cash.Proof.z qq113 qq327 (@Cash.Proof.azr ℝ qq6 qq113)
     let qq329 := Cash.Proof.node qq80 qq322
     have qq330 := Cash.Proof.both _ _ _ _ _ _ _ qq328 qq324 (@Cash.Proof.aj ℝ qq6 qq113 qq329)
     have qq331 := @Cash.Proof.aj ℝ qq6 qq75 (Cash.Proof.node qq113 qq329)
     have qq333 := @Cash.Proof.cLeaf ℝ qq6 qq42 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq334 := @Cash.Proof.cLeaf ℝ qq6 qq79 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq335 := @Cash.Proof.cLeaf ℝ qq6 qq99 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have qq336 := @Cash.Proof.right1 ℝ _ qq291 qq272 (Cash.Proof.leaf ⟨1, 0, 1⟩ qq99) Cash.Proof.z qq291 qq335 (@Cash.Proof.azr ℝ qq6 qq291)
     have qq337 := Cash.Proof.both _ _ _ _ _ _ _ qq334 qq336 (@Cash.Proof.azl ℝ qq6 qq291)
     have qq338 := Cash.Proof.right1 _ _ _ _ _ qq337 (@Cash.Proof.aj ℝ qq6 qq113 qq291)
     have qq339 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.node qq113 qq291)
     have qq341 := @Cash.Proof.cLeaf ℝ qq6 qq103 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq342 := Cash.Proof.both _ _ _ _ _ _ _ qq112 qq341 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
     have qq348 := And.right (And.right (@Cash.Rules.abs_rule ℝ qq6 qq47))
     have qq349 := @Cash.Proof.cLeaf ℝ qq6 qq60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq350 := @Cash.Proof.normNeg ℝ _ (-qq47) qq63 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq60) qq130 qq349
     have qq351 := @Cash.Proof.aj ℝ qq6 qq131 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq60)
     have qq352 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 (|qq47|)) qq350 qq351
     have qq353 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq352 (And.left qq348)
     have qq354 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq135 rfl
     let qq355 := Cash.Proof.node qq123 qq137
     have qq356 := @Cash.Proof.mulR ℝ _ qq131 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq60) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq68) qq137 qq123 qq355 qq134 qq354 (@Cash.Proof.ajs ℝ qq6 qq137 qq123)
     have qq357 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq27 qq353 qq356) qq182 (@Cash.Proof.aj ℝ _ qq355 _)
     let qq358 := Cash.Proof.node qq180 qq245
     have qq359 := @Cash.Proof.left1 ℝ _ qq180 (Cash.Proof.node qq178 qq176) (Cash.Proof.node qq229 qq230) qq245 qq358 qq246 (@Cash.Proof.aj ℝ qq6 qq180 qq245)
     have qq360 := Cash.Proof.right0 _ _ _ _ _ qq359 (@Cash.Proof.aj ℝ qq6 qq358 qq237)
     have qq361 := @Cash.Proof.aj ℝ qq6 qq355 (Cash.Proof.node qq358 qq237)
     have qq362 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq357 qq242 (Cash.Proof.left1 _ _ _ _ _ qq360 qq361)
     have qq363 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 qq103) rfl
     have qq364 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (Nat.cast q) _ _ _ 1 qq219) rfl
     have qq365 := Cash.Proof.mulL _ _ _ _ _ _ qq363 qq364 (@Cash.Proof.ajs ℝ qq6 qq291 qq287)
     have qq366 := Cash.Proof.heqMul _ _ _ (Or.resolve_left qq195 qq198) qq365
     have qq367 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq221) rfl
     have qq368 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq103) rfl
     have qq369 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq221) qq312
     have qq370 := Cash.Proof.heqMul _ _ _ qq366 (Cash.Proof.mulL _ _ _ _ _ _ qq367 qq368 qq369)
     have qq371 := @Cash.Proof.aLeaf ℝ qq6 qq221 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
     let qq372 := Cash.Proof.node qq178 qq287
     have qq373 := @Cash.Proof.left1 ℝ _ qq178 qq230 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq221) qq287 qq372 qq371 (@Cash.Proof.aj ℝ qq6 qq178 qq287)
     have qq374 := Cash.Proof.left1 _ _ _ _ _ qq373 (@Cash.Proof.aj ℝ qq6 qq180 qq372)
     let qq375 := Cash.Proof.node qq236 qq291
     have qq376 := @Cash.Proof.left1 ℝ _ qq236 qq107 qq312 qq291 qq375 qq320 (@Cash.Proof.aj ℝ qq6 qq236 qq291)
     let qq377 := Cash.Proof.node qq180 qq372
     have qq378 := Cash.Proof.both _ _ _ _ _ _ _ qq374 qq376 (@Cash.Proof.aj ℝ qq6 qq377 qq375)
     have qq379 := @Cash.Proof.aj ℝ qq6 qq355 (Cash.Proof.node qq377 qq375)
     have qq380 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq362 qq370 (Cash.Proof.left1 _ _ _ _ _ qq378 qq379)
     have qq381 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq274 qq284 (@Cash.Proof.both ℝ _ qq271 _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ qq106 qq230 qq271 _ _ (@Cash.Proof.aj ℝ _ qq271 qq230) (@Cash.Proof.aj ℝ _ qq106 _))
       (@Cash.Proof.both ℝ _ qq239 qq272 qq125 qq107 _ _ _ (@Cash.Proof.aj ℝ _ qq239 qq125) (@Cash.Proof.ajs ℝ _ qq272 qq107) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have qq382 := @Cash.Proof.left0 ℝ _ qq239 qq125 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq202) Cash.Proof.z qq125 qq303 (@Cash.Proof.azl ℝ qq6 qq125)
     have qq383 := @Cash.Proof.right1 ℝ _ qq305 qq291 qq107 Cash.Proof.z qq305 qq341 (@Cash.Proof.azr ℝ qq6 qq305)
     let qq384 := Cash.Proof.node qq305 qq272
     have qq385 := @Cash.Proof.left0 ℝ _ qq107 qq272 (Cash.Proof.node qq305 qq291) qq305 qq384 qq383 (@Cash.Proof.aj ℝ qq6 qq305 qq272)
     have qq386 := Cash.Proof.both _ _ _ _ _ _ _ qq382 qq385 (@Cash.Proof.aj ℝ qq6 qq125 qq384)
     have qq387 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq106 (Cash.Proof.node qq271 qq230)) (Cash.Proof.node qq125 qq384)
     have qq389 := @Cash.Proof.cLeaf ℝ qq6 qq221 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq390 := @Cash.Proof.both ℝ _ qq178 qq287 qq271 qq230 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq325 qq389 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
     let qq391 := Cash.Proof.node qq106 qq180
     have qq392 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq6 qq180 qq106) qq390 (@Cash.Proof.azr ℝ qq6 qq391)
     have qq393 := Cash.Proof.left0 _ _ _ _ _ qq304 (@Cash.Proof.azl ℝ qq6 qq291)
     have qq394 := Cash.Proof.right0 _ _ _ _ _ qq393 (@Cash.Proof.aj ℝ qq6 qq291 qq272)
     let qq395 := Cash.Proof.node qq125 qq322
     have qq396 := @Cash.Proof.right1 ℝ _ qq125 qq384 qq375 qq322 qq395 qq394 (@Cash.Proof.aj ℝ qq6 qq125 qq322)
     have qq397 := Cash.Proof.both _ _ _ _ _ _ _ qq392 qq396 (@Cash.Proof.aj ℝ qq6 qq391 qq395)
     have qq398 := @Cash.Proof.aj ℝ qq6 qq355 (Cash.Proof.node qq391 qq395)
     have qq400 := @Cash.Proof.cLeaf ℝ qq6 qq76 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq401 := @Cash.Proof.cLeaf ℝ qq6 qq98 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq402 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq98) qq75 qq137 Cash.Proof.z qq75 qq401 (@Cash.Proof.azl ℝ qq6 qq75)
     have qq403 := Cash.Proof.both _ _ _ _ _ _ _ qq400 qq402 (@Cash.Proof.azl ℝ qq6 qq75)
     have qq404 := @Cash.Proof.cLeaf ℝ qq6 qq48 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq405 := @Cash.Proof.right0 ℝ _ qq106 qq180 qq113 Cash.Proof.z qq180 qq404 (@Cash.Proof.azl ℝ qq6 qq180)
     have qq406 := @Cash.Proof.cLeaf ℝ qq6 qq79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq407 := Cash.Proof.both _ _ _ _ _ _ _ qq341 qq335 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
     have qq408 := Cash.Proof.both _ _ _ _ _ _ _ qq406 qq407 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
     have qq409 := Cash.Proof.both _ _ _ _ _ _ _ qq405 qq408 (@Cash.Proof.azr ℝ qq6 qq180)
     have qq410 := Cash.Proof.both _ _ _ _ _ _ _ qq403 qq409 (@Cash.Proof.aj ℝ qq6 qq75 qq180)
     have qq412 := @Cash.Proof.cLeaf ℝ qq6 qq44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq413 := Cash.Proof.both _ _ _ _ _ _ _ qq333 qq412 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
     have qq415 := fun (qq1 : ¬qq3 ≤ (rexp W / Nat.cast q - 2 * HR.rad K) / 2) => have qq309 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq308 (@Cash.Proof.negLE ℝ _ qq3 _ qq1) :);
       have qq319 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq295 qq309 (Cash.Proof.left1 _ _ _ _ _ qq317 qq318) :); have qq332 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq249 qq319
       (Cash.Proof.left1 _ _ _ _ _ qq330 qq331) :); have qq340 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq140 qq332 (Cash.Proof.both _ _ _ _ _ _ _ qq333 qq338 qq339) :); have qq344 := (fun
       (qq119 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node qq106 qq107)) => have qq343 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq119 qq340 qq342 :); (Cash.Proof.hfalse qq343 :) :); have qq345 := (Or.resolve_left
       (Or.imp qq110 qq117 (And.right qq118)) qq344 :); have qq346 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq101 qq345 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ qq113 qq107 _ _ _ (@Cash.Proof.ajs ℝ _ _ qq107)
       (@Cash.Proof.aj ℝ _ qq113 _)) (@Cash.Proof.aj ℝ _ _ _)) :); have qq347 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq82 qq346 (@Cash.Proof.both ℝ _ _ qq80 _ _ _ _ _ (@Cash.Proof.left1 ℝ _ qq77 qq75 _ _ _
       (@Cash.Proof.ajs ℝ _ qq75 _) (@Cash.Proof.aj ℝ _ qq77 _)) (@Cash.Proof.right1 ℝ _ qq113 _ qq80 _ _ (@Cash.Proof.aj ℝ _ qq80 _) (@Cash.Proof.aj ℝ _ qq113 _)) (@Cash.Proof.aj ℝ _ _ _)) :);
       have qq388 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq381 qq309 (Cash.Proof.left1 _ _ _ _ _ qq386 qq387) :); have qq399 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq380 qq388
       (Cash.Proof.left1 _ _ _ _ _ qq397 qq398) :); have qq411 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq347 qq399 qq410 :); have qq414 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _
       (Cash.Proof.hmul _ _ _ _ _ qq27 qq37 qq46) qq411 qq413 :); (Cash.Proof.hfalse qq414 :)
     exact Classical.byContradiction qq415)
  have ne : box.Nonempty := ⟨_, hin Classical.ofNonempty Classical.ofNonempty⟩
  have hlog := HR.box_upper _ _ (fun _ => W - log q) ne (by intro; exact (sub_add_cancel ..).le)
  rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul] at hlog
  change log box.card ≤ _ at hlog
  have le := Nat.card_le_card_of_injective
    (fun (x : Set.range (highs q f)) i =>
      (⟨x.val i, by obtain ⟨_,a,rfl⟩ := x; exact hin a i⟩ : ↥box))
    (fun x y e => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i)))
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := I), Nat.card_eq_fintype_card (α := ↥box),
    Fintype.card_coe] at le
  have le' := log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr le)
  rw [Nat.cast_pow, log_pow] at le'
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1 qqi2 qqi3 _ _ _
   have qq2 := @to_charZero _ _ qqi2
   have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have qq4 := @Cash.Rules.natNonneg ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Fintype.card I)
   have qq10 := fun (qq1 : ¬Config.rangeLog (highs q f) ≤ Nat.cast (Fintype.card I) * (Nat.cast (finrank ℚ K) * (W - rdLog K / 2 - log (Nat.cast q)))) => have qq5 : (0 : ℝ) ≤ (Nat.cast (Fintype.card I)) := (qq4 :);
     have qq6 : ((log (Nat.cast (Finset.card box))) : ℝ) ≤ (Nat.cast (finrank ℚ K) * (W - log (Nat.cast q)) - Nat.cast (finrank ℚ K) * rdLog K / 2) := (hlog :);
     have qq7 : ((log (Nat.cast (Nat.card (Set.Elem (Set.range (highs q f)))))) : ℝ) ≤ (Nat.cast (Fintype.card I) * log (Nat.cast (Finset.card box))) := (le' :);
     have qq8 : ((Nat.cast (Fintype.card I) * (Nat.cast (finrank ℚ K) * (W - rdLog K / 2 - log (Nat.cast q)))) : ℝ) < (log (Nat.cast (Nat.card (Set.Elem (Set.range (highs q f)))))) := ((not_le.mp qq1) :);
     (lt_irrefl _ (by linear_combination (mul_nonneg (sub_nonneg.mpr qq5) (sub_nonneg.mpr qq6)) + qq7 + qq8 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction qq10)

lemma Safe.rms (h : Safe K q T) (w : Arch K → ℝ)
    (f : α → I → 𝓞 K) (hf : ∀ a σ, RMS (fun i => har σ (f a i)) (exp (w σ))) :
    Config.rangeLog (highs q f) ≤ Fintype.card I *
      ((∑ σ, (w σ + T * exp (-w σ) + HR.gaussianVol - rdLog K / 2)) -
        finrank ℚ K * log q) := by
  have hq : 0 < (q : ℝ) := by (set_option backward.isDefEq.respectTransparency false in
                               rename_i qqi1 qqi2 _ _ _ _
                               let qq2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                               let qq3 : ℝ := Cash.Proof.pre (Nat.cast q) 1 Cash.Proof.eps
                               have qq4 := @Cash.Proof.cLeaf ℝ qq2 qq3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have qq5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 (Nat.cast q)) qq4
                               have qq6 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq3)
                               have qq7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq2) qq5 qq6
                               have qq9 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                               have qq10 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ qq2) (@Cash.Proof.normOne ℝ qq2) qq9
                               have qq11 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have qq12 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ qq10 qq11
                               have qq13 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq3) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                               have qq14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (Nat.cast q)) qq12 qq13
                               have qq15 := @Cash.Proof.sendGap ℝ qq2 ℕ (Cash.embeddingNat ℝ) 0 q rfl (@And.left _ _ h)
                               have qq16 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq3)
                               have qq17 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ qq2 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ qq14 qq15) (Cash.Proof.right0 _ _ _ _ _ qq11 qq16)
                               have qq18 := @Cash.Proof.cLeaf ℝ qq2 qq3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have qq20 := fun (qq1 : @Not (@LT.lt ℝ _ 0 (Nat.cast q))) => have qq8 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq7 (Cash.Proof.negLT _ _ _ qq1) :);
                                 have qq19 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq8 qq17 qq18 :); (Cash.Proof.hfalse qq19 :)
                               exact Classical.byContradiction qq20)
  have sr : 0 ≤ T - q * HR.rad K := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 qqi2 _ _ _ _
     let qq2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have qq3 := @Embeddings.instNonemptyRingHom _ _ _ _ Complex.instCharZero qqi2 Complex.isAlgClosed
     let qq4 := DFunLike.coe (F := 𝓞 K →+ ℝ) (β := fun (x : 𝓞 K) => ℝ) (har Classical.ofNonempty) (low q (OfNat.ofNat (nat_lit 0)))
     have qq5 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
       (And.left (@Cash.Rules.abs_rule ℝ qq2 qq4))
     have qq6 := @Cash.Proof.epsL ℝ qq2 (Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps)
     have qq7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast q) _ _ _ 1 qq6) rfl
     have qq8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (Nat.cast q)) (@Cash.Proof.normAtom ℝ qq2 (HR.rad K)) qq7
     let qq9 := Cash.Proof.pre (Nat.cast q) 1 (Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps)
     have qq10 := @Cash.Proof.cLeaf ℝ qq2 qq9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 T) (Cash.Proof.normNeg _ _ _ qq8 qq10) (@Cash.Proof.ajs ℝ _ _ _)
     have qq12 := @Cash.Proof.cLeaf ℝ qq2 qq9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let qq13 := Cash.Proof.pre T 1 Cash.Proof.eps
     have qq14 := @Cash.Proof.cLeaf ℝ qq2 qq13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq15 := Cash.Proof.both _ _ _ _ _ _ _ qq12 qq14 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
     have qq16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq2) (Cash.Proof.normNeg _ _ _ qq11 qq15) (@Cash.Proof.azl ℝ _ _)
     let qq18 := |qq4|
     let qq19 := Cash.Proof.pre qq18 (nat_lit 1) Cash.Proof.eps
     have qq20 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq19) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq9)
     have qq21 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 qq18) qq8 qq20
     have qq22 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq2 qq9) rfl
     have qq23 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq2 qq19) (@Eq.refl Bool true)
     let qq24 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq9
     let qq25 := Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } qq19
     have qq26 := Cash.Proof.mulR _ _ _ _ _ _ qq22 qq23 (@Cash.Proof.aj ℝ qq2 qq24 qq25)
     have qq27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq2 2) qq21 qq26
     have qq28 := @Cash.Proof.cLeaf ℝ qq2 qq9 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have qq29 := @Cash.Proof.cLeaf ℝ qq2 qq19 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have qq30 := @Cash.Proof.both ℝ _ qq24 qq25 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq9) (Cash.Proof.leaf ⟨0, 2, 0⟩ qq19) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq28 qq29 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
     have qq31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 T) (Cash.Proof.normNeg _ _ _ qq27 qq30) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have qq32 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq31 (@And.right _ _ h _ _)
     have qq33 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq2 qq9) rfl
     have qq34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq2 qq13) rfl
     have qq35 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq2 qq19) (@Eq.refl Bool true)
     let qq36 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq13
     let qq37 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq19
     have qq38 := Cash.Proof.mulL _ _ _ _ _ _ qq34 qq35 (@Cash.Proof.aj ℝ qq2 qq36 qq37)
     let qq39 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq9
     have qq40 := @Cash.Proof.aj ℝ qq2 qq39 (Cash.Proof.node qq36 qq37)
     have qq41 := Cash.Proof.hmul _ _ _ _ _ qq32 (@Cash.Proof.hpos ℝ qq2 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq33 qq38 qq40)
     have qq42 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq2) (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
     let qq43 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq13
     have qq44 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 T) qq42 (@Cash.Proof.azr ℝ qq2 qq43)
     have qq45 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq44 (@nn _ _ qqi2 _ _ h)
     have qq46 := Cash.Proof.hmul _ _ _ _ _ qq45 (@Cash.Proof.hpos ℝ qq2 (⟨1, 0, 1⟩) rfl) qq34
     have qq47 := @Cash.Proof.aLeaf ℝ qq2 qq13 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
     let qq48 := Cash.Proof.node qq43 qq37
     have qq49 := @Cash.Proof.left0 ℝ _ qq36 qq37 qq36 qq43 qq48 qq47 (@Cash.Proof.aj ℝ qq2 qq43 qq37)
     have qq50 := Cash.Proof.left1 _ _ _ _ _ qq49 (@Cash.Proof.aj ℝ qq2 qq39 qq48)
     have qq51 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq41 qq46 qq50
     have qq53 := @Cash.Proof.cLeaf ℝ qq2 qq19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq55 := fun (qq1 : ¬0 ≤ T - Nat.cast q * HR.rad K) => have qq17 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq16 (Cash.Proof.negLE _ _ _ qq1) :); have qq52 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq17 qq51
       (@Cash.Proof.both ℝ _ _ _ qq39 qq48 _ qq37 qq37 qq10 (@Cash.Proof.right0 ℝ _ qq43 qq37 _ _ qq37 (@Cash.Proof.cLeaf ℝ _ qq13 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ qq37)) (@Cash.Proof.azl ℝ _ qq37)) :);
       have qq54 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq5 qq52 qq53 :); (Cash.Proof.hfalse qq54 :)
     exact Classical.byContradiction qq55)
  have hs := Set.finite_range (highs q f)
  unfold Config.rangeLog
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hs]
  refine (HR.rms_upper _ (hs.toFinset_nonempty.mpr (Set.range_nonempty _))
    (fun σ => (q : ℝ)⁻¹ * (exp (w σ) + (T - q * HR.rad K)))
    (fun σ => (w σ + T * exp (-w σ)) - log q) ?_ ?_).trans ?_
  · intro x hx σ
    obtain ⟨a,rfl⟩ := hs.mem_toFinset.mp hx
    refine RMS.of_le_mul ((hf a σ).close (y := fun i => q * har σ (high q (f a i))) sr ?_)
      (inv_nonneg.mpr hq.le) ?_
    swap
    · intro i
      rw [norm_mul, norm_natCast, inv_mul_cancel_left₀ hq.ne']
      exact le_rfl
    intro i
    have := congrArg (har σ) (high_low q (f a i))
    rw [map_add, map_nsmul, nsmul_eq_mul] at this
    rw [Real.norm_eq_abs]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 qqi2 _ _ _ _
     let qq2 := DFunLike.coe (har σ) (high q (f a i))
     let qq3 := DFunLike.coe (har σ) (f a i)
     let qq4 := Nat.cast q * qq2 - qq3
     let qq5 := |qq4|
     let qq7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let qq8 := |qq4|
     let qq9 := Cash.Proof.pre qq2 1 Cash.Proof.eps
     have qq10 := Cash.Proof.preL (Nat.cast q) _ _ _ 1 (@Cash.Proof.epsL ℝ qq7 qq9)
     have qq11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq10 (@Eq.refl Bool true)
     have qq12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 (Nat.cast q)) (@Cash.Proof.normAtom ℝ qq7 qq2) qq11
     let qq13 := Cash.Proof.pre qq3 1 Cash.Proof.eps
     have qq14 := @Cash.Proof.cLeaf ℝ qq7 qq13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq3) qq14
     let qq16 := Cash.Proof.pre (Nat.cast q) 1 qq9
     let qq17 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq16
     let qq18 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq13
     have qq19 := Cash.Proof.normSub _ _ _ _ _ qq12 qq15 (@Cash.Proof.aj ℝ qq7 qq17 qq18)
     let qq20 := Cash.Proof.pre qq5 1 Cash.Proof.eps
     have qq21 := @Cash.Proof.cLeaf ℝ qq7 qq20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq5) qq21
     let qq23 := Cash.Proof.node qq17 qq18
     let qq24 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq20
     have qq25 := Cash.Proof.normSub _ _ _ _ _ qq19 qq22 (@Cash.Proof.aj ℝ qq7 qq23 qq24)
     have qq27 := fun (qq6 : qq8 = qq4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq25 qq6
     have qq29 := @Cash.Proof.cLeaf ℝ qq7 qq16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq30 := @Cash.Proof.cLeaf ℝ qq7 qq13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let qq31 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq16
     let qq32 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq13
     have qq33 := @Cash.Proof.both ℝ _ qq17 qq18 qq31 qq32 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq29 qq30 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
     let qq34 := Cash.Proof.node qq31 qq32
     have qq35 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ qq19 qq33) qq22 (@Cash.Proof.aj ℝ qq7 qq34 qq24)
     have qq37 := fun (qq28 : qq8 = -qq4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq35 qq28
     have qq38 := And.right (And.right (@Cash.Rules.abs_rule ℝ qq7 qq4))
     let qq40 := DFunLike.coe (har σ) (low q (f a i))
     let qq41 := Cash.Proof.pre qq40 1 Cash.Proof.eps
     have qq42 := @Cash.Proof.cLeaf ℝ qq7 qq41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq40) qq42
     have qq44 := @Cash.Proof.cLeaf ℝ qq7 qq41 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let qq45 := Cash.Proof.pre |qq40| 1 Cash.Proof.eps
     let qq46 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq41
     have qq47 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq45) qq46
     have qq48 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 (|qq40|)) (Cash.Proof.normNeg _ _ _ qq43 qq44) qq47
     have qq49 := And.right (And.right (@Cash.Rules.abs_rule ℝ qq7 qq40))
     have qq50 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq48 (And.left qq49)
     have qq51 := @Cash.Proof.epsL ℝ qq7 (Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps)
     have qq52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast q) _ _ _ 1 qq51) rfl
     have qq53 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 (Nat.cast q)) (@Cash.Proof.normAtom ℝ qq7 (HR.rad K)) qq52
     let qq54 := Cash.Proof.pre (Nat.cast q) 1 (Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps)
     have qq55 := @Cash.Proof.cLeaf ℝ qq7 qq54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq56 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 T) (Cash.Proof.normNeg _ _ _ qq53 qq55) (@Cash.Proof.ajs ℝ _ _ _)
     have qq57 := @Cash.Proof.cLeaf ℝ qq7 qq54 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let qq58 := Cash.Proof.pre T 1 Cash.Proof.eps
     have qq59 := @Cash.Proof.cLeaf ℝ qq7 qq58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq60 := Cash.Proof.both _ _ _ _ _ _ _ qq57 qq59 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
     have qq61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq5) (Cash.Proof.normNeg _ _ _ qq56 qq60) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have qq63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAdd ℝ _ qq40 _ qq46 qq17 _ (@Cash.Proof.normAtom ℝ qq7 qq40) qq12 (@Cash.Proof.aj ℝ _ qq46 qq17))
       (@Cash.Proof.both ℝ _ qq46 qq17 _ qq31 _ _ _ qq42 qq29 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z))) (@Cash.Proof.right1 ℝ _ _ qq31 qq32 qq34 _ (@Cash.Proof.ajs ℝ _ qq32 qq31) (@Cash.Proof.aj ℝ _ _ qq34))
     have qq64 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq63 this
     have qq66 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 (|qq40|)) qq53 (@Cash.Proof.ajs ℝ _ _ _)
     have qq67 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 qq54) rfl
     have qq68 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 qq45) (@Eq.refl Bool true)
     let qq69 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq54
     let qq70 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq45
     have qq71 := Cash.Proof.mulR _ _ _ _ _ _ qq67 qq68 (@Cash.Proof.aj ℝ qq7 qq69 qq70)
     have qq72 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq7 2) qq66 qq71
     have qq73 := @Cash.Proof.cLeaf ℝ qq7 qq54 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have qq74 := @Cash.Proof.cLeaf ℝ qq7 qq45 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have qq75 := @Cash.Proof.both ℝ _ qq69 qq70 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq54) (Cash.Proof.leaf ⟨0, 2, 0⟩ qq45) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq73 qq74 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
     have qq76 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 T) (Cash.Proof.normNeg _ _ _ qq72 qq75) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have qq77 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq76 (@And.right _ _ h σ _)
     have qq78 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq54) rfl
     have qq79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq58) rfl
     have qq80 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq45) (@Eq.refl Bool true)
     let qq81 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq58
     let qq82 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq45
     have qq83 := Cash.Proof.mulL _ _ _ _ _ _ qq79 qq80 (@Cash.Proof.aj ℝ qq7 qq81 qq82)
     let qq84 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq54
     have qq85 := @Cash.Proof.aj ℝ qq7 qq84 (Cash.Proof.node qq81 qq82)
     have qq86 := Cash.Proof.hmul _ _ _ _ _ qq77 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq78 qq83 qq85)
     have qq87 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq7) (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
     let qq88 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq58
     have qq89 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 T) qq87 (@Cash.Proof.azr ℝ qq7 qq88)
     have qq90 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq89 (@nn _ _ qqi2 _ _ h)
     have qq91 := Cash.Proof.hmul _ _ _ _ _ qq90 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) qq79
     have qq92 := @Cash.Proof.aLeaf ℝ qq7 qq58 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
     let qq93 := Cash.Proof.node qq88 qq82
     have qq94 := @Cash.Proof.left0 ℝ _ qq81 qq82 qq81 qq88 qq93 qq92 (@Cash.Proof.aj ℝ qq7 qq88 qq82)
     have qq95 := Cash.Proof.left1 _ _ _ _ _ qq94 (@Cash.Proof.aj ℝ qq7 qq84 qq93)
     have qq96 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq86 qq91 qq95
     let qq97 := Cash.Proof.node qq24 qq82
     have qq98 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq24 qq82) (@Cash.Proof.aj ℝ qq7 qq88 qq97)
     let qq99 := Cash.Proof.node qq88 qq97
     have qq100 := Cash.Proof.left1 _ _ _ _ _ qq98 (@Cash.Proof.aj ℝ qq7 qq23 qq99)
     have qq101 := @Cash.Proof.aj ℝ qq7 qq84 (Cash.Proof.node qq23 qq99)
     have qq103 := @Cash.Proof.cLeaf ℝ qq7 qq16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq104 := Cash.Proof.both _ _ _ _ _ _ _ qq103 qq14 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
     have qq105 := @Cash.Proof.cLeaf ℝ qq7 qq58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq106 := @Cash.Proof.right0 ℝ _ qq24 qq82 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq20) Cash.Proof.z qq82 qq21 (@Cash.Proof.azl ℝ qq7 qq82)
     have qq107 := Cash.Proof.both _ _ _ _ _ _ _ qq105 qq106 (@Cash.Proof.azl ℝ qq7 qq82)
     have qq108 := Cash.Proof.both _ _ _ _ _ _ _ qq104 qq107 (@Cash.Proof.azl ℝ qq7 qq82)
     let qq109 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq41
     have qq110 := Cash.Proof.left0 _ _ _ _ _ qq55 (@Cash.Proof.azl ℝ qq7 qq109)
     have qq111 := Cash.Proof.both _ _ _ _ _ _ _ qq110 qq108 (@Cash.Proof.aj ℝ qq7 qq109 qq82)
     have qq116 := And.left (And.right (@Cash.Rules.abs_rule ℝ qq7 qq40))
     have qq117 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ qq40 _ qq109 _ (@Cash.Proof.normAtom ℝ qq7 (|qq40|)) qq43 (@Cash.Proof.ajs ℝ _ _ qq109)) qq116
     have qq118 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq41) (@Eq.refl Bool true)
     have qq119 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq16) rfl
     have qq120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq13) (@Eq.refl Bool true)
     have qq121 := @Cash.Proof.mulL ℝ _ qq31 qq32 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq17 qq18 qq23 qq119 qq120 (@Cash.Proof.aj ℝ qq7 qq17 qq18)
     have qq122 := @Cash.Proof.mulL ℝ _ qq109 qq34 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq46 qq23 (Cash.Proof.node qq46 qq23) qq118 qq121 (@Cash.Proof.aj ℝ qq7 qq46 qq23)
     have qq129 := fun (qq1 : ¬qq5 ≤ T - Nat.cast q * HR.rad K) => have qq62 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq61 (Cash.Proof.negLE _ _ _ qq1) :); have qq65 := (Cash.Proof.hadd _ _ _ _ _ qq62 qq64
       (@Cash.Proof.both ℝ _ _ _ _ qq34 _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.ajs ℝ _ _ qq34) (@Cash.Proof.aj ℝ _ _ _)) :); have qq114 := (fun (qq39 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node qq23 qq24)) =>
       have qq102 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq39 qq96 (Cash.Proof.right1 _ _ _ _ _ qq100 qq101) :); have qq112 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq65 qq102 qq111 :);
       have qq113 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq50 qq112 (@Cash.Proof.both ℝ _ qq46 _ qq109 qq82 _ _ _ qq42 (@Cash.Proof.cLeaf ℝ _ qq45 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) :);
       (Cash.Proof.hfalse qq113 :) :); have qq123 := (Cash.Proof.hadd _ _ _ _ _ qq62 (Cash.Proof.heqMul _ _ _ qq64 qq122) (@Cash.Proof.both ℝ _ _ _ qq46 qq23 _ _ _ (@Cash.Proof.aj ℝ _ _ qq46) (@Cash.Proof.ajs ℝ _ _ qq23)
       (@Cash.Proof.aj ℝ _ _ _)) :); have qq127 := (fun (qq115 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node qq34 qq24)) => have qq124 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq115 qq96
       (@Cash.Proof.right1 ℝ _ qq84 qq93 _ _ _ (@Cash.Proof.left1 ℝ _ qq34 qq24 qq93 qq99 _ qq98 (@Cash.Proof.aj ℝ _ qq34 qq99)) (@Cash.Proof.aj ℝ _ qq84 _)) :);
       have qq125 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq123 qq124 (@Cash.Proof.both ℝ _ _ _ qq84 _ qq46 qq82 _ (@Cash.Proof.left0 ℝ _ _ qq46 qq84 _ qq46 qq55 (@Cash.Proof.azl ℝ _ qq46))
       (@Cash.Proof.both ℝ _ qq23 _ qq34 qq99 _ qq82 qq82 qq33 qq107 (@Cash.Proof.azl ℝ qq7 qq82)) (@Cash.Proof.aj ℝ _ qq46 qq82)) :); have qq126 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq117 qq125
       (@Cash.Proof.both ℝ _ qq109 _ qq46 qq82 _ _ _ qq44 (@Cash.Proof.cLeaf ℝ _ qq45 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) :); (Cash.Proof.hfalse qq126 :) :);
       (Or.elim (Or.imp qq27 qq37 (And.right qq38)) qq114 qq127 :)
     exact Classical.byContradiction qq129)
  · intro σ
    rw [exp_sub, exp_log hq]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 qqi2 _ _ _ _
     let qq2 := rexp (w σ + T * rexp (-w σ))
     let qq4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let qq5 : ℝ := Cash.Proof.pre (Nat.cast q) 1 Cash.Proof.eps
     have qq6 := @Cash.Proof.cLeaf ℝ qq4 qq5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 (Nat.cast q)) qq6
     let qq8 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq5
     have qq9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq4) qq7 (@Cash.Proof.azl ℝ qq4 qq8)
     have qq11 := fun (qq3 : @Eq ℝ (Nat.cast q) 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq9 qq3
     let qq13 : ℝ := (Nat.cast q)⁻¹
     let qq14 := Cash.Proof.pre qq13 1 Cash.Proof.eps
     have qq15 := Cash.Proof.preL (Nat.cast q) _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq14)
     have qq16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq15 rfl
     have qq17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (Nat.cast q)) (@Cash.Proof.normAtom ℝ qq4 qq13) qq16
     have qq18 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (Nat.cast q) 1 qq14) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq4) (Cash.Proof.normNeg _ _ _ qq17 qq18) (@Cash.Proof.aj ℝ _ _ _)
     have qq21 := fun (qq12 : Nat.cast q * qq13 = OfNat.ofNat (nat_lit 1)) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq19 qq12
     have qq22 := And.right (@Cash.Rules.inv_rule ℝ qq4 (Nat.cast q))
     have qq23 := Or.imp qq11 qq21 (And.right (And.right (And.right qq22)))
     have qq25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq4) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq26 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq5)
     have qq27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (Nat.cast q)) qq25 qq26
     have qq28 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq27 hq
     have qq29 := @Cash.Proof.cLeaf ℝ qq4 qq5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq31 := fun (qq24 : Cash.Proof.Holds Cash.Proof.Kind.eq qq8) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq24 qq28 qq29)
     let qq32 := Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps
     have qq33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq32) rfl
     have qq34 := Cash.Proof.preL qq13 _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq32)
     have qq35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (Nat.cast q) _ _ _ 1 qq34) (@Eq.refl Bool true)
     let qq36 := Cash.Proof.pre (Nat.cast q) 1 (Cash.Proof.pre qq13 1 qq32)
     let qq37 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq36
     have qq38 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq32) qq37
     have qq39 := Cash.Proof.heqMul _ _ _ (Or.resolve_left qq23 qq31) (Cash.Proof.mulL _ _ _ _ _ _ qq33 qq35 qq38)
     have qq40 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq36) (@Eq.refl Bool true)
     have qq41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq32) rfl
     have qq42 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq36) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq32)
     have qq43 := Cash.Proof.heqMul _ _ _ qq39 (Cash.Proof.mulL _ _ _ _ _ _ qq40 qq41 qq42)
     let qq44 := Cash.Proof.pre (rexp (w σ)) 1 Cash.Proof.eps
     have qq45 := @Cash.Proof.cLeaf ℝ qq4 qq44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let qq46 := Cash.Proof.pre T 1 Cash.Proof.eps
     have qq47 := @Cash.Proof.cLeaf ℝ qq4 qq46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq48 := Cash.Proof.both _ _ _ _ _ _ _ qq45 qq47 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq49 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ T _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ T) (@Cash.Proof.aj ℝ _ _ _)) qq48
     have qq50 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq44) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq46))
     have qq51 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) qq49 qq50
     have qq52 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq51 (scale_guard (w σ) T)
     have qq55 := fun (qq53 : 0 < qq13) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ qq13 _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq13) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ qq4)
       (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) qq53
     have qq58 := fun (qq56 : @LE.le ℝ _ (Nat.cast q) 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq9 qq56
     have qq61 := fun (qq59 : Cash.Proof.Holds Cash.Proof.Kind.ge qq8) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq59 qq28 qq29)
     have qq62 := Or.resolve_right (Or.imp qq55 qq58 (And.left (And.right qq22))) qq61
     have qq63 := Cash.Proof.preR qq13 _ _ _ 1 (@Cash.Proof.epsR ℝ qq4 qq46)
     have qq64 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq63 rfl
     have qq65 := Cash.Proof.preR qq13 _ _ _ 1 (@Cash.Proof.epsR ℝ qq4 qq44)
     have qq66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq65 rfl
     let qq67 := Cash.Proof.pre qq13 1 qq44
     let qq68 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq67
     let qq69 := Cash.Proof.pre qq13 1 qq46
     let qq70 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq69
     have qq71 := Cash.Proof.mulL _ _ _ _ _ _ qq66 qq64 (@Cash.Proof.aj ℝ qq4 qq68 qq70)
     have qq72 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq14)
     have qq73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq72 (@Eq.refl Bool true)
     let qq74 := Cash.Proof.pre qq2 1 qq14
     have qq75 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq74) (Cash.Proof.node qq68 qq70)
     have qq76 := Cash.Proof.hmul _ _ _ _ _ qq52 qq62 (Cash.Proof.mulL _ _ _ _ _ _ qq73 qq71 qq75)
     have qq77 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (Nat.cast q) 1 qq32) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq78 := Cash.Proof.preL (Nat.cast q) _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq32)
     have qq79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq78 rfl
     have qq80 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (Nat.cast q)) (@Cash.Proof.normAtom ℝ qq4 (HR.rad K)) qq79
     have qq81 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 T) (Cash.Proof.normNeg _ _ _ qq80 qq77) (@Cash.Proof.ajs ℝ _ _ _)
     have qq82 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (rexp (w σ))) qq81 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have qq83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (Nat.cast q) _ _ _ 1 qq34) (@Eq.refl Bool true)
     have qq84 := Cash.Proof.preL qq13 _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq44)
     have qq85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq84 rfl
     have qq86 := Cash.Proof.preL qq13 _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq46)
     have qq87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq86 rfl
     let qq88 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq67
     let qq89 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq69
     have qq90 := Cash.Proof.mulR _ _ _ _ _ _ qq85 qq87 (@Cash.Proof.aj ℝ qq4 qq88 qq89)
     let qq91 := Cash.Proof.node qq88 qq89
     have qq92 := Cash.Proof.mulR _ _ _ _ _ _ qq83 qq90 (@Cash.Proof.aj ℝ qq4 qq37 qq91)
     have qq93 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (Nat.cast q)) (@Cash.Proof.normAtom ℝ qq4 (Nat.cast q)) (@Cash.Proof.normAtom ℝ qq4 qq13)) qq82 qq92
     have qq94 := Cash.Proof.normAdd _ _ _ _ _ qq93 (@Cash.Proof.normAtom ℝ qq4 (HR.rad K)) (@Cash.Proof.left0 ℝ _ qq37 qq91 _ _ _ (@Cash.Proof.aj ℝ _ qq37 _) (@Cash.Proof.aj ℝ _ _ qq91))
     have qq95 := @Cash.Proof.cLeaf ℝ qq4 qq74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq96 := Eq.trans (@Cash.Rules.div_rule ℝ qq4 qq2 (Nat.cast q)) (@Cash.Proof.normMul ℝ _ qq2 qq13 _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) (@Cash.Proof.normAtom ℝ qq4 qq13) qq73)
     let qq97 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq74
     let qq98 := Cash.Proof.node qq37 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq32)
     have qq99 := @Cash.Proof.aj ℝ qq4 qq98 (Cash.Proof.node qq91 qq97)
     have qq100 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq4 qq91 qq97) qq99
     have qq101 := Cash.Proof.normSub _ _ _ _ _ qq94 (Cash.Proof.normNeg _ _ _ qq96 qq95) qq100
     have qq103 := @Cash.Proof.cLeaf ℝ qq4 qq67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq104 := @Cash.Proof.cLeaf ℝ qq4 qq69 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq105 := @Cash.Proof.both ℝ _ qq68 qq70 qq88 qq89 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq103 qq104 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq106 := @Cash.Proof.both ℝ _ (Cash.Proof.node qq68 qq70) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq74) qq91 qq97 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq105 qq95 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq107 := Cash.Proof.right1 _ _ _ _ _ qq106 (@Cash.Proof.azr ℝ qq4 qq98)
     have qq110 := fun (qq1 : ¬(Nat.cast q)⁻¹ * (rexp (w σ) + (T - Nat.cast q * HR.rad K)) + HR.rad K ≤ qq2 / Nat.cast q) => have qq102 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq101 (@Cash.Proof.negLE ℝ _ _ _ qq1) :);
       have qq108 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq76 qq102 qq107 :); have qq109 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq43 qq108 (@Cash.Proof.both ℝ _ _ _ qq37 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq36 _ _
       (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ qq32 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) :); (Cash.Proof.hfalse qq109 :)
     exact Classical.byContradiction qq110)
  · simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 qqi2 qqi3 _ _ _
     let qq2 : ℝ := Nat.cast (Fintype.card I)
     let qq3 := ∑ x, w x
     let qq4 := ∑ x, T * rexp (-w x)
     let qq5 := qq3 + qq4
     have qq6 := @to_charZero _ _ qqi2
     let qq7 : ℝ := Nat.cast (finrank ℚ K)
     let qq8 := log (Nat.cast q)
     have qq9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let qq10 := qq7 * (rdLog K / 2)
     let qq11 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have qq12 := @Cash.Proof.epsL ℝ qq11 (Cash.Proof.pre qq8 1 Cash.Proof.eps)
     have qq13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq7 _ _ _ 1 qq12) rfl
     have qq14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq7) (@Cash.Proof.normAtom ℝ qq11 qq8) qq13
     let qq15 := Cash.Proof.pre qq7 1 (Cash.Proof.pre qq8 1 Cash.Proof.eps)
     have qq16 := @Cash.Proof.cLeaf ℝ qq11 qq15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let qq17 := Cash.Proof.pre qq3 1 Cash.Proof.eps
     let qq18 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq17
     let qq19 := Cash.Proof.pre qq4 1 Cash.Proof.eps
     let qq20 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq19
     have qq21 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq3) (@Cash.Proof.normAtom ℝ qq11 qq4) (@Cash.Proof.ajs ℝ qq11 qq18 qq20)
     let qq22 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq15
     have qq23 := @Cash.Proof.aj ℝ qq11 qq20 (Cash.Proof.node qq22 qq18)
     have qq24 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq18 qq22) qq23
     have qq25 := Cash.Proof.normSub _ _ _ _ _ qq21 (Cash.Proof.normNeg _ _ _ qq14 qq16) qq24
     have qq26 := @Cash.Proof.epsL ℝ qq11 (Cash.Proof.pre HR.gaussianVol 1 Cash.Proof.eps)
     have qq27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq7 _ _ _ 1 qq26) rfl
     have qq28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq7) (@Cash.Proof.normAtom ℝ qq11 HR.gaussianVol) qq27
     have qq29 := Cash.Proof.normAdd _ _ _ _ _ qq25 qq28 (@Cash.Proof.left1 ℝ _ qq20 _ _ _ _ (@Cash.Proof.left1 ℝ _ qq22 qq18 _ _ _ (@Cash.Proof.aj ℝ _ qq18 _) (@Cash.Proof.aj ℝ _ qq22 _)) (@Cash.Proof.aj ℝ _ qq20 _))
     have qq30 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps) rfl
     have qq31 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ qq11 2) qq30
     let qq32 := Cash.Proof.pre (rdLog K) 1 Cash.Proof.eps
     have qq33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq11 qq32) rfl
     have qq34 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 (rdLog K)) qq31 qq33
     have qq35 := Eq.trans (@Cash.Rules.div_rule ℝ qq11 (rdLog K) 2) qq34
     have qq36 := Cash.Proof.preL qq7 _ _ _ 1 (@Cash.Proof.epsL ℝ qq11 qq32)
     have qq37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq36 rfl
     have qq38 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq7) qq35 qq37
     let qq39 := Cash.Proof.pre qq7 1 qq32
     have qq40 := @Cash.Proof.cLeaf ℝ qq11 qq39 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have qq41 := Cash.Proof.normSub _ _ _ _ _ qq29 (Cash.Proof.normNeg _ _ _ qq38 qq40) (@Cash.Proof.aj ℝ _ _ _)
     have qq42 := @Cash.Proof.preL ℝ _ qq2 Cash.Proof.eps qq17 qq17 1 (@Cash.Proof.epsL ℝ qq11 qq17)
     have qq43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq42 (@Eq.refl Bool true)
     let qq44 := Cash.Proof.pre qq7 1 (Cash.Proof.pre HR.gaussianVol 1 Cash.Proof.eps)
     have qq45 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL ℝ qq11 qq44)
     have qq46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq45 (@Eq.refl Bool true)
     let qq47 := Cash.Proof.pre qq2 1 qq17
     let qq48 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq47
     let qq49 := Cash.Proof.pre qq2 1 qq44
     let qq50 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq49
     have qq51 := Cash.Proof.mulR _ _ _ _ _ _ qq43 qq46 (@Cash.Proof.ajs ℝ qq11 qq48 qq50)
     have qq52 := @Cash.Proof.preL ℝ _ qq2 Cash.Proof.eps qq15 qq15 1 (@Cash.Proof.epsL ℝ qq11 qq15)
     have qq53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq52 (@Eq.refl Bool true)
     let qq54 := Cash.Proof.pre qq2 1 qq15
     let qq55 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq54
     let qq56 := Cash.Proof.node qq50 qq48
     have qq57 := Cash.Proof.mulR _ _ _ _ _ _ qq53 qq51 (@Cash.Proof.aj ℝ qq11 qq55 qq56)
     have qq58 := @Cash.Proof.preL ℝ _ qq2 Cash.Proof.eps qq19 qq19 1 (@Cash.Proof.epsL ℝ qq11 qq19)
     have qq59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq58 (@Eq.refl Bool true)
     let qq60 := Cash.Proof.pre qq2 1 qq19
     let qq61 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq60
     let qq62 := Cash.Proof.node qq55 qq56
     have qq63 := Cash.Proof.mulR _ _ _ _ _ _ qq59 qq57 (@Cash.Proof.ajs ℝ qq11 qq61 qq62)
     have qq64 := @Cash.Proof.preL ℝ _ qq2 Cash.Proof.eps qq39 qq39 1 (@Cash.Proof.epsL ℝ qq11 qq39)
     have qq65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) qq64 (@Eq.refl Bool true)
     let qq66 := Cash.Proof.node qq62 qq61
     let qq67 := Cash.Proof.pre qq2 1 qq39
     let qq68 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq67
     have qq69 := Cash.Proof.mulR _ _ _ _ _ _ qq63 qq65 (@Cash.Proof.ajs ℝ qq11 qq66 qq68)
     have qq70 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq2) qq41 qq69
     have qq71 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ qq5 _ _ _ _ qq21 qq28 (@Cash.Proof.left1 ℝ _ qq20 qq18 _ _ _ (@Cash.Proof.aj ℝ _ qq18 _) (@Cash.Proof.aj ℝ _ qq20 _))) (Cash.Proof.normNeg _ _ _ qq38 qq40)
       (@Cash.Proof.aj ℝ _ _ _)
     have qq72 := Cash.Proof.normSub _ _ _ _ _ qq71 (@Cash.Proof.normNeg ℝ _ _ _ qq22 qq14 qq16) (@Cash.Proof.left0 ℝ _ _ _ qq22 _ _ (@Cash.Proof.left1 ℝ _ qq20 _ qq22 _ _ (@Cash.Proof.ajs ℝ _ _ qq22) (@Cash.Proof.aj ℝ _ qq20 _))
       (@Cash.Proof.aj ℝ _ _ _))
     have qq73 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq2) qq72 qq69
     have qq74 := @Cash.Proof.cLeaf ℝ qq11 qq67 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have qq75 := @Cash.Proof.cLeaf ℝ qq11 qq60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq76 := @Cash.Proof.cLeaf ℝ qq11 qq54 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq77 := @Cash.Proof.cLeaf ℝ qq11 qq49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq78 := @Cash.Proof.cLeaf ℝ qq11 qq47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let qq79 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq49
     let qq80 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq47
     have qq81 := @Cash.Proof.both ℝ _ qq50 qq48 qq79 qq80 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq77 qq78 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
     have qq82 := Cash.Proof.both _ _ _ _ _ _ _ qq76 qq81 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
     have qq83 := Cash.Proof.both _ _ _ _ _ _ _ qq82 qq75 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
     have qq84 := @Cash.Proof.both ℝ _ qq68 qq66 (Cash.Proof.leaf ⟨1, 0, 1⟩ qq67) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq54) (Cash.Proof.node qq79 qq80)) (Cash.Proof.leaf
       ⟨0, 1, 0⟩ qq60)) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq74 qq83 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
     have qq85 := Cash.Proof.normSub _ _ _ _ _ qq70 (Cash.Proof.normNeg _ _ _ qq73 qq84) qq84
     have qq88 := fun (qq1 : ¬qq2 * (qq5 - qq7 * qq8 + qq7 * HR.gaussianVol - qq10) ≤ qq2 * (qq5 + qq7 * HR.gaussianVol - qq10 - Nat.cast (finrank ℚ K) * qq8)) => have qq86 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq85
       (@Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq87 := (Cash.Proof.hadd _ _ _ _ _ qq86 (@Cash.Proof.hz ℝ qq11) (@Cash.Proof.azl ℝ qq11 Cash.Proof.z) :); (Cash.Proof.hfalse qq87 :)
     exact Classical.byContradiction qq88)

end OAI.NumberTheory.RankCircuits.DES
