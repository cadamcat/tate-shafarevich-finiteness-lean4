-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.PF.Tangent
public import OAI.NumberTheory.RankCircuits.PF.Kernel

/-!
# Exchange rules

Any price respecting exchanges obeys all the required laws.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}

open OAI.NumberTheory.ExtendedRiemannHypothesis Filter Topology

namespace Session

variable {s : Session P K} {p : Goods S K → ℝ}

lemma Stable.one_way {x y g} (hp : s.Stable p)
    (h : ∀ b, 0 ≤ b → ∀ r : ℝ, 0 < r →
      s.Q (b + r • x) + r*g ≤ s.Q (b + r • y)) :
    bill p x + g ≤ bill p y := by
  rw [← max_self (bill p y)]
  exact hp x y y g (fun b hb r hr =>
    ⟨0,le_rfl,zero_le_one, by simpa using h b hb r hr⟩)

variable [Fintype V] [Nonempty V]

lemma Stable.mul (hp : s.Stable p) (x y : Goods S K) :
    p (x*y) = p x + p y := by
  have he (b) (hb : 0 ≤ b) (r : ℝ) (hr : 0 < r) :
      s.Q (b + r • lot (x*y)) = s.Q (b + r • (lot x + lot y)) := by
    obtain ⟨a,ha⟩ := P.realize hb
    obtain ⟨k,hk⟩ := P.exists_rate hr.le
    refine tendsto_nhds_unique (s.limit (ha.mul (.pow hk (x*y)))) ?_
    simpa only [smul_add, mul_pow] using s.limit (ha.mul ((Rate.pow hk x).mul (.pow hk y)))

  have h1 := hp.one_way (x := lot (x*y)) (y := lot x + lot y) (g := 0)
    (fun b hb r hr => by simp [he b hb r hr])
  have h2 := hp.one_way (x := lot x + lot y) (y := lot (x*y)) (g := 0)
    (fun b hb r hr => by simp [he b hb r hr])
  simp only [map_add,bill_lot,add_zero] at h1 h2
  exact le_antisymm h1 h2

omit [Fintype V] [Nonempty V] in
private lemma binary_many {x y z : Goods S K} {g : ℝ}
    (h : ∀ a, s.raw (a*x) + g ≤ max (s.raw (a*y)) (s.raw (a*z)))
    (a : Goods S K) (k : ℕ) :
    ∃ i j : ℕ, i+j=k ∧
      s.raw (a * x^k) + k*g ≤ s.raw (a * (y^i * z^j)) := by
  induction k generalizing a with
  | zero => exact ⟨0,0,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨i,j,e,hk⟩ := ih (a*x)
    rw [show a*x*x^k = a * x^(k+1) by rw [pow_succ]; ac_rfl,
        show a*x*(y^i*z^j) = a*(y^i*z^j)*x by ac_rfl] at hk
    rcases le_max_iff.mp (h (a*(y^i*z^j))) with h|h
    · refine ⟨i+1,j,by omega, ?_⟩
      rw [pow_succ y, show a*(y^i*y*z^j) = a*(y^i*z^j)*y by ac_rfl]
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 _
       have q2 := @Submonoid.instSubmonoidClass (Transcendence.Schanuel.TensorPrice.Obj K S) Transcendence.Schanuel.TensorPrice.instCommMonoidWithZeroObj.toMonoidWithZero.toMulZeroOneClass.toMulOneClass
       let q3 := raw s (a * x ^ (k + 1))
       let q4 := raw s (a * (y ^ i * z ^ j) * y)
       let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       let q6 := raw s (a * (y ^ i * z ^ j) * x)
       let q7 := Cash.Proof.pre q6 1 Cash.Proof.eps
       let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
       let q9 := Cash.Proof.pre g 1 Cash.Proof.eps
       let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
       have q11 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q6) (@Cash.Proof.normAtom ℝ q5 g) (@Cash.Proof.ajs ℝ q5 q8 q10)
       have q12 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q13 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
       have q15 := @Cash.Proof.both ℝ _ q10 q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9) q14 Cash.Proof.z Cash.Proof.z Cash.Proof.z q12 q13 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       let q16 := Cash.Proof.pre q4 1 Cash.Proof.eps
       let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
       have q18 := @Cash.Proof.aj ℝ q5 q17 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q9) q14)
       have q19 := @Cash.Proof.normSub _ q5 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) (Cash.Proof.normNeg _ _ _ q11 q15) q18
       have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 h
       have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q9) rfl
       have q22 := Cash.Proof.preL (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q9)
       have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
       have q24 := Cash.Proof.mulL _ _ _ _ _ _ q21 q23 (@Cash.Proof.ajs ℝ _ q10 _)
       have q25 := Cash.Proof.normMul _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.castNatAdd ℝ _ k _) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNat ℝ _ 1) (@Cash.Proof.ajs ℝ _ _ _)))
         (@Cash.Proof.normAtom ℝ q5 g) q24
       let q26 := Cash.Proof.pre q3 1 Cash.Proof.eps
       let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ q26
       let q28 := Cash.Proof.pre (Nat.cast k) 1 q9
       let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
       have q30 := @Cash.Proof.aj ℝ q5 q27 (Cash.Proof.node q29 q10)
       have q31 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q25 q30
       have q32 := @Cash.Proof.cLeaf ℝ q5 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q33 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
       have q34 := @Cash.Proof.normNeg ℝ _ q4 q17 q33 (@Cash.Proof.normAtom ℝ q5 q4) q32
       let q35 := Cash.Proof.node q33 q10
       have q36 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q10 q33) (@Cash.Proof.aj ℝ q5 q29 q35)
       have q37 := @Cash.Proof.aj ℝ q5 q27 (Cash.Proof.node q29 q35)
       have q38 := Cash.Proof.normSub _ _ _ _ _ q31 q34 (Cash.Proof.left1 _ _ _ _ _ q36 q37)
       have q40 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast k)) (@Cash.Proof.normAtom ℝ q5 g) q23
       have q41 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q40 (@Cash.Proof.aj ℝ q5 q27 q29)
       have q42 := @Cash.Proof.cLeaf ℝ q5 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q43 := @Cash.Proof.cLeaf ℝ q5 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q44 := @Cash.Proof.both ℝ _ q27 q29 (Cash.Proof.leaf ⟨0, 1, 0⟩ q26) (Cash.Proof.leaf ⟨0, 1, 0⟩ q28) Cash.Proof.z Cash.Proof.z Cash.Proof.z q42 q43 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q6) (Cash.Proof.normNeg _ _ _ q41 q44) (@Cash.Proof.right1 ℝ _ _ _ q8 _ _ (@Cash.Proof.ajs ℝ _ q8 _) (@Cash.Proof.aj ℝ _ _ _))
       have q46 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q45 hk
       let q47 := Cash.Proof.node q10 q8
       have q48 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q10 q8) (@Cash.Proof.aj ℝ q5 q33 q47)
       have q49 := Cash.Proof.both _ _ _ _ _ _ _ q43 q48 (@Cash.Proof.azl ℝ q5 (Cash.Proof.node q33 q47))
       have q50 := Cash.Proof.both _ _ _ _ _ _ _ q42 q49 (@Cash.Proof.azl ℝ q5 (Cash.Proof.node q33 q47))
       have q52 := fun (q1 : ¬q3 + Nat.cast (k + 1) * g ≤ q4) => have q39 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q38 (@Cash.Proof.negLE ℝ _ _ q4 q1) :); have q51 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q20
         (Cash.Proof.hadd _ _ _ _ _ q39 q46 q50) (@Cash.Proof.both ℝ _ q17 _ q33 q47 _ _ _ q32 (@Cash.Proof.both ℝ _ _ q14 q10 q8 _ _ _ (@Cash.Proof.cLeaf ℝ _ q9 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q7 _ _ rfl)
         (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q51 :)
       exact Classical.byContradiction q52)
    · refine ⟨i,j+1,by omega, ?_⟩
      rw [pow_succ z, ← mul_assoc (y^i), ← mul_assoc]
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 _
       have q2 := @Submonoid.instSubmonoidClass (Transcendence.Schanuel.TensorPrice.Obj K S) Transcendence.Schanuel.TensorPrice.instCommMonoidWithZeroObj.toMonoidWithZero.toMulZeroOneClass.toMulOneClass
       let q3 := raw s (a * x ^ (k + 1))
       have q4 := @SubmonoidClass.toMulMemClass _ _ _ _ q2
       let q5 := raw s (a * (y ^ i * z ^ j) * z)
       let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       let q7 := raw s (a * (y ^ i * z ^ j) * x)
       let q8 := Cash.Proof.pre q7 1 Cash.Proof.eps
       let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
       let q10 := Cash.Proof.pre g 1 Cash.Proof.eps
       let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
       have q12 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q7) (@Cash.Proof.normAtom ℝ q6 g) (@Cash.Proof.ajs ℝ q6 q9 q11)
       have q13 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q14 := @Cash.Proof.cLeaf ℝ q6 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
       have q16 := @Cash.Proof.both ℝ _ q11 q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) q15 Cash.Proof.z Cash.Proof.z Cash.Proof.z q13 q14 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       let q17 := Cash.Proof.pre q5 1 Cash.Proof.eps
       let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
       have q19 := @Cash.Proof.aj ℝ q6 q18 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) q15)
       have q20 := @Cash.Proof.normSub _ q6 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q5) (Cash.Proof.normNeg _ _ _ q12 q16) q19
       have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q20 h
       have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q10) rfl
       have q23 := Cash.Proof.preL (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q10)
       have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
       have q25 := Cash.Proof.mulL _ _ _ _ _ _ q22 q24 (@Cash.Proof.ajs ℝ _ q11 _)
       have q26 := Cash.Proof.normMul _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.castNatAdd ℝ _ k _) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNat ℝ _ 1) (@Cash.Proof.ajs ℝ _ _ _)))
         (@Cash.Proof.normAtom ℝ q6 g) q25
       let q27 := Cash.Proof.pre q3 1 Cash.Proof.eps
       let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
       let q29 := Cash.Proof.pre (Nat.cast k) 1 q10
       let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
       have q31 := @Cash.Proof.aj ℝ q6 q28 (Cash.Proof.node q30 q11)
       have q32 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q26 q31
       have q33 := @Cash.Proof.cLeaf ℝ q6 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q34 := Cash.Proof.leaf ⟨0, 1, 0⟩ q17
       have q35 := @Cash.Proof.normNeg ℝ _ q5 q18 q34 (@Cash.Proof.normAtom ℝ q6 q5) q33
       let q36 := Cash.Proof.node q34 q11
       have q37 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q11 q34) (@Cash.Proof.aj ℝ q6 q30 q36)
       have q38 := @Cash.Proof.aj ℝ q6 q28 (Cash.Proof.node q30 q36)
       have q39 := Cash.Proof.normSub _ _ _ _ _ q32 q35 (Cash.Proof.left1 _ _ _ _ _ q37 q38)
       have q41 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast k)) (@Cash.Proof.normAtom ℝ q6 g) q24
       have q42 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q41 (@Cash.Proof.aj ℝ q6 q28 q30)
       have q43 := @Cash.Proof.cLeaf ℝ q6 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q44 := @Cash.Proof.cLeaf ℝ q6 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q45 := @Cash.Proof.both ℝ _ q28 q30 (Cash.Proof.leaf ⟨0, 1, 0⟩ q27) (Cash.Proof.leaf ⟨0, 1, 0⟩ q29) Cash.Proof.z Cash.Proof.z Cash.Proof.z q43 q44 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q46 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q7) (Cash.Proof.normNeg _ _ _ q42 q45) (@Cash.Proof.right1 ℝ _ _ _ q9 _ _ (@Cash.Proof.ajs ℝ _ q9 _) (@Cash.Proof.aj ℝ _ _ _))
       have q47 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q46 hk
       let q48 := Cash.Proof.node q11 q9
       have q49 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q11 q9) (@Cash.Proof.aj ℝ q6 q34 q48)
       have q50 := Cash.Proof.both _ _ _ _ _ _ _ q44 q49 (@Cash.Proof.azl ℝ q6 (Cash.Proof.node q34 q48))
       have q51 := Cash.Proof.both _ _ _ _ _ _ _ q43 q50 (@Cash.Proof.azl ℝ q6 (Cash.Proof.node q34 q48))
       have q53 := fun (q1 : ¬q3 + Nat.cast (k + 1) * g ≤ q5) => have q40 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q39 (@Cash.Proof.negLE ℝ _ _ q5 q1) :); have q52 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q21
         (Cash.Proof.hadd _ _ _ _ _ q40 q47 q51) (@Cash.Proof.both ℝ _ q18 _ q34 q48 _ _ _ q33 (@Cash.Proof.both ℝ _ _ q15 q11 q9 _ _ _ (@Cash.Proof.cLeaf ℝ _ q10 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q8 _ _ rfl)
         (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q52 :)
       exact Classical.byContradiction q53)


lemma Stable.binary {x y z : Goods S K} {g : ℝ}
    (hp : s.Stable p)
    (h : ∀ a, s.raw (a*x) + g ≤ max (s.raw (a*y)) (s.raw (a*z))) :
    p x + g ≤ max (p y) (p z) := by
  rw [← bill_lot p x, ← bill_lot p y, ← bill_lot p z]
  apply hp
  intro b hb r hr
  obtain ⟨a,ha⟩ := P.realize hb
  obtain ⟨k,hk⟩ := P.exists_rate hr.le
  choose i j e hh using fun n => binary_many h (a n) (k n)
  obtain ⟨u,tu⟩ := limit_between (tendsto_const_nhds (x := 0)) hk
    (f := fun n => P.ρ n * i n) (Eventually.of_forall (fun n =>
      by constructor <;> (first
                          | (set_option backward.isDefEq.respectTransparency false in
                             let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                             have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                             have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (P.ρ n) 1 Cash.Proof.eps))
                             have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (P.ρ n)) q3 q4
                             have q6 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q5 (@Market.ρpos V S P n)
                             have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                             have q8 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast (i n)) 1 Cash.Proof.eps))
                             have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast (i n))) q7 q8
                             have q10 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 (@Cash.Rules.natNonneg ℝ q2 (i n))
                             have q11 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Nat.cast (i n)) 1 Cash.Proof.eps)
                             have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (P.ρ n) _ _ _ 1 q11) rfl
                             have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (P.ρ n)) (@Cash.Proof.normAtom ℝ q2 (Nat.cast (i n))) q12
                             have q14 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (P.ρ n) 1 (Cash.Proof.pre (Nat.cast (i n)) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q15 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (P.ρ n) 1 (Cash.Proof.pre (Nat.cast (i n)) 1 Cash.Proof.eps)))
                             have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q13 q14) q15
                             have q19 := fun (q1 : ¬0 ≤ P.ρ n * Nat.cast (i n)) => have q17 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 (Cash.Proof.negLE _ _ _ q1) :); have q18 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _
                               (Cash.Proof.hmul _ _ _ _ _ q6 q10 q12) q17 q14 :); (Cash.Proof.hfalse q18 :)
                             exact Classical.byContradiction q19)
                          | (set_option backward.isDefEq.respectTransparency false in
                             let q2 := P.ρ n
                             let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                             let q4 : ℝ := Cash.Proof.pre (Nat.cast (i n)) 1 Cash.Proof.eps
                             have q5 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q6 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast (j n)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q7 := Cash.Proof.both _ _ _ _ _ _ _ q5 q6 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                             have q8 := Cash.Proof.normNeg _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.castNatAdd ℝ _ _ _) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.aj ℝ _ _ _))) q7
                             have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast (k n))) q8 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                             have q10 := @Cash.Proof.sendCmp ℝ q3 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.eq (i n + j n) (k n) (e n)
                             have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                             have q12 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast (j n)) 1 Cash.Proof.eps))
                             have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast (j n))) q11 q12
                             have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 (@Cash.Rules.natNonneg ℝ q3 (j n))
                             have q15 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.certify _ _ _ _ q9 q10) q14 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _))
                             have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                             have q17 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
                             have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) q16 q17
                             have q19 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 (@Market.ρpos V S P n)
                             have q20 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q4)
                             have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q20 rfl
                             let q22 : ℝ := Cash.Proof.pre (Nat.cast (k n)) 1 Cash.Proof.eps
                             have q23 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q22)
                             have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                             let q25 := Cash.Proof.pre q2 1 q22
                             have q26 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 q4)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q25)
                             have q27 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q15 q19 (Cash.Proof.mulL _ _ _ _ _ _ q21 q24 q26)
                             have q28 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q4)
                             have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                             have q30 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) (@Cash.Proof.normAtom ℝ q3 (Nat.cast (i n))) q29
                             have q31 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q22)
                             have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
                             have q33 := @Cash.Proof.normMul ℝ _ q2 (Nat.cast (k n)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q22) (Cash.Proof.leaf ⟨1, 0, 0⟩ q25)
                               (@Cash.Proof.normAtom ℝ q3 q2) (@Cash.Proof.normAtom ℝ q3 (Nat.cast (k n))) q32
                             have q34 := @Cash.Proof.cLeaf ℝ q3 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q35 := @Cash.Proof.normNeg ℝ _ (q2 * Nat.cast (k n)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q25) (Cash.Proof.leaf ⟨0, 1, 0⟩ q25) q33 q34
                             have q36 := Cash.Proof.normSub _ _ _ _ _ q30 q35 (@Cash.Proof.ajs ℝ _ _ _)
                             have q39 := fun (q1 : ¬q2 * Nat.cast (i n) ≤ q2 * Nat.cast (k n)) => have q37 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q36 (Cash.Proof.negLE _ _ _ q1) :);
                               have q38 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q27 q37 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q34 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q38 :)
                             exact Classical.byContradiction q39))))
  have tv : Tendsto (fun n => P.ρ n * j n) P.ultra (𝓝 (r-u)) :=
    (hk.sub tu).congr (fun n => by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 := P.ρ n
                                    let q3 := q2 * Nat.cast (k n) - q2 * Nat.cast (i n)
                                    let q4 := q2 * Nat.cast (j n)
                                    let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                    let q6 : ℝ := Cash.Proof.pre (Nat.cast (i n)) 1 Cash.Proof.eps
                                    have q7 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    let q8 : ℝ := Cash.Proof.pre (Nat.cast (j n)) 1 Cash.Proof.eps
                                    have q9 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q10 := Cash.Proof.both _ _ _ _ _ _ _ q7 q9 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                    have q11 := Cash.Proof.normNeg _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.castNatAdd ℝ _ _ _) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _)
                                      (@Cash.Proof.aj ℝ _ _ _))) q10
                                    have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast (k n))) q11 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                    have q13 := @Cash.Proof.sendCmp ℝ q5 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.eq (i n + j n) (k n) (e n)
                                    have q14 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
                                    have q15 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                                    let q16 : ℝ := Cash.Proof.pre (Nat.cast (k n)) 1 Cash.Proof.eps
                                    have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q16) rfl
                                    let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                    have q19 := @Cash.Proof.aj ℝ q5 q18 (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
                                    have q20 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q18 (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
                                    have q21 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q15 q17 q19) q14 q20
                                    have q22 := Cash.Proof.heqMul _ _ _ (Cash.Proof.certify _ _ _ _ q12 q13) q21
                                    have q23 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q6)
                                    have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                                    have q25 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q16)
                                    have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q25 rfl
                                    let q27 := Cash.Proof.pre q2 1 q6
                                    let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
                                    let q29 := Cash.Proof.pre q2 1 q16
                                    let q30 := Cash.Proof.leaf ⟨0, 1, 0⟩ q29
                                    have q31 := Cash.Proof.mulL _ _ _ _ _ _ q24 q26 (@Cash.Proof.ajs ℝ q5 q28 q30)
                                    have q32 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q8)
                                    have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
                                    let q34 := Cash.Proof.node q30 q28
                                    let q35 := Cash.Proof.pre q2 1 q8
                                    let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ q35
                                    have q37 := Cash.Proof.mulL _ _ _ _ _ _ q31 q33 (@Cash.Proof.ajs ℝ q5 q34 q36)
                                    have q39 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q8)
                                    have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
                                    let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)
                                    have q42 := @Cash.Proof.normMul ℝ _ q2 (Nat.cast (j n)) q41 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) q36 (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 (Nat.cast (j n))) q40
                                    have q43 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q16)
                                    have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 rfl
                                    let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
                                    have q46 := @Cash.Proof.normMul ℝ _ q2 (Nat.cast (k n)) q41 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) q45 (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 (Nat.cast (k n))) q44
                                    have q47 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q6)
                                    have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
                                    have q49 := @Cash.Proof.normMul ℝ _ q2 (Nat.cast (i n)) q41 q18 q28 (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 (Nat.cast (i n))) q48
                                    have q50 := @Cash.Proof.cLeaf ℝ q5 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    let q51 := Cash.Proof.leaf ⟨0, 1, 0⟩ q27
                                    have q52 := @Cash.Proof.normNeg ℝ _ (q2 * Nat.cast (i n)) q28 q51 q49 q50
                                    have q53 := Cash.Proof.normSub _ _ _ _ _ q46 q52 (@Cash.Proof.aj ℝ q5 q45 q51)
                                    have q54 := @Cash.Proof.cLeaf ℝ q5 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q55 := @Cash.Proof.cLeaf ℝ q5 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q56 := @Cash.Proof.both ℝ _ q45 q51 q30 q28 Cash.Proof.z Cash.Proof.z Cash.Proof.z q54 q55 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                    let q57 := Cash.Proof.node q45 q51
                                    have q58 := Cash.Proof.normSub _ _ _ _ _ q42 (@Cash.Proof.normNeg ℝ _ q3 q57 q34 q53 q56) (@Cash.Proof.aj ℝ q5 q36 q34)
                                    have q59 := fun (q38 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q4) => Cash.Proof.certify _ _ _ _ q58 q38
                                    have q61 := @Cash.Proof.cLeaf ℝ q5 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    let q62 := Cash.Proof.leaf ⟨0, 1, 0⟩ q35
                                    have q63 := Cash.Proof.normSub _ _ _ _ _ q53 (@Cash.Proof.normNeg ℝ _ q4 q36 q62 q42 q61) (@Cash.Proof.ajs ℝ q5 q57 q62)
                                    have q64 := fun (q60 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q3) => Cash.Proof.certify _ _ _ _ q63 q60
                                    have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q35) (@Eq.refl Bool true)
                                    have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q29) (@Eq.refl Bool true)
                                    have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q27) (@Eq.refl Bool true)
                                    have q69 := @Cash.Proof.mulL ℝ _ q30 q28 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q45 q51 q57 q67 q68 (@Cash.Proof.aj ℝ q5 q45 q51)
                                    have q70 := @Cash.Proof.mulL ℝ _ q36 q34 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q62 q57 (Cash.Proof.node q62 q57) q66 q69 (@Cash.Proof.aj ℝ q5 q62 q57)
                                    have q71 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q22 q37) q70
                                    have q72 := @Cash.Proof.cLeaf ℝ q5 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q73 := Cash.Proof.both _ _ _ _ _ _ _ q72 q50 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                    have q74 := Cash.Proof.both _ _ _ _ _ _ _ q61 q73 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                    have q76 := fun (q65 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q36 q34)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q65 q71 q74)
                                    have q79 := fun (q1 : ¬q3 = q4) => have q77 := (Or.resolve_left (Or.imp q59 q64 (Cash.Proof.neCases _ _ _ q1)) q76 :); have q78 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q22 q37) q77 q74 :);
                                      (Cash.Proof.hfalse q78 :)
                                    exact Classical.byContradiction q79))
  have hupos := ge_of_tendsto' tu (show ∀ n, 0 ≤ P.ρ n * i n from fun n => by (set_option backward.isDefEq.respectTransparency false in
                                                                               let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                               have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                               have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (P.ρ n) 1 Cash.Proof.eps))
                                                                               have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (P.ρ n)) q3 q4
                                                                               have q6 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q5 (@Market.ρpos V S P n)
                                                                               have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                               have q8 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast (i n)) 1 Cash.Proof.eps))
                                                                               have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast (i n))) q7 q8
                                                                               have q10 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 (@Cash.Rules.natNonneg ℝ q2 (i n))
                                                                               have q11 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Nat.cast (i n)) 1 Cash.Proof.eps)
                                                                               have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (P.ρ n) _ _ _ 1 q11) rfl
                                                                               have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (P.ρ n)) (@Cash.Proof.normAtom ℝ q2 (Nat.cast (i n))) q12
                                                                               have q14 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (P.ρ n) 1 (Cash.Proof.pre (Nat.cast (i n)) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q15 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (P.ρ n) 1 (Cash.Proof.pre (Nat.cast (i n)) 1 Cash.Proof.eps)))
                                                                               have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q13 q14) q15
                                                                               have q19 := fun (q1 : ¬0 ≤ P.ρ n * Nat.cast (i n)) => have q17 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 (Cash.Proof.negLE _ _ _ q1) :);
                                                                                 have q18 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q6 q10 q12) q17 q14 :); (Cash.Proof.hfalse q18 :)
                                                                               exact Classical.byContradiction q19))
  have hvpos := ge_of_tendsto' tv (show ∀ n, 0 ≤ P.ρ n * j n from fun n => by (set_option backward.isDefEq.respectTransparency false in
                                                                               let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                               have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                               have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (P.ρ n) 1 Cash.Proof.eps))
                                                                               have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (P.ρ n)) q3 q4
                                                                               have q6 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q5 (@Market.ρpos V S P n)
                                                                               have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                               have q8 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast (j n)) 1 Cash.Proof.eps))
                                                                               have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast (j n))) q7 q8
                                                                               have q10 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 (@Cash.Rules.natNonneg ℝ q2 (j n))
                                                                               have q11 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Nat.cast (j n)) 1 Cash.Proof.eps)
                                                                               have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (P.ρ n) _ _ _ 1 q11) rfl
                                                                               have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (P.ρ n)) (@Cash.Proof.normAtom ℝ q2 (Nat.cast (j n))) q12
                                                                               have q14 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (P.ρ n) 1 (Cash.Proof.pre (Nat.cast (j n)) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q15 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (P.ρ n) 1 (Cash.Proof.pre (Nat.cast (j n)) 1 Cash.Proof.eps)))
                                                                               have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q13 q14) q15
                                                                               have q19 := fun (q1 : ¬0 ≤ P.ρ n * Nat.cast (j n)) => have q17 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 (Cash.Proof.negLE _ _ _ q1) :);
                                                                                 have q18 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q6 q10 q12) q17 q14 :); (Cash.Proof.hfalse q18 :)
                                                                               exact Classical.byContradiction q19))
  refine ⟨u/r, by (set_option backward.isDefEq.respectTransparency false in
                   let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                   have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                   have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre u 1 Cash.Proof.eps))
                   have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 u) q3 q4
                   have q6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q5 hupos
                   have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                   have q9 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r⁻¹ 1 Cash.Proof.eps))
                   have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (r⁻¹)) q8 q9
                   have q12 := fun (q7 : 0 < r⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q10 q7
                   let q14 := Cash.Proof.pre r 1 Cash.Proof.eps
                   have q15 := @Cash.Proof.cLeaf ℝ q2 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 r) q15
                   have q17 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
                   have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q16 q17
                   have q20 := fun (q13 : r ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 q13
                   have q21 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 r))
                   have q23 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q14)
                   have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 r) q3 q23
                   have q25 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q24 hr
                   have q26 := @Cash.Proof.cLeaf ℝ q2 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q28 := fun (q22 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q22 q25 q26)
                   have q29 := Or.resolve_right (Or.imp q12 q20 (And.left q21)) q28
                   have q30 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre r⁻¹ 1 Cash.Proof.eps)
                   have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL u _ _ _ 1 q30) rfl
                   have q32 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre u 1 (Cash.Proof.pre r⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q33 := Cash.Proof.normNeg _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.div_rule ℝ _ u r) (@Cash.Proof.normMul ℝ _ u _ _ _ _ (@Cash.Proof.normAtom ℝ q2 u) (@Cash.Proof.normAtom ℝ q2 (r⁻¹)) q31)) q32
                   have q34 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre u 1 (Cash.Proof.pre r⁻¹ 1 Cash.Proof.eps)))
                   have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q33 q34
                   have q38 := fun (q1 : ¬0 ≤ u / r) => have q36 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q35 (Cash.Proof.negLE _ _ _ q1) :); have q37 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _
                     (Cash.Proof.hmul _ _ _ _ _ q6 q29 q31) q36 q32 :); (Cash.Proof.hfalse q37 :)
                   exact Classical.byContradiction q38), by (set_option backward.isDefEq.respectTransparency false in
                                                             let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                             have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                             have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre u 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 u) q4
                                                             let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps)
                                                             have q7 := @Cash.Proof.aj ℝ q2 q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre u 1 Cash.Proof.eps))
                                                             have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 r) q5 q7
                                                             have q9 := @Cash.Proof.azr ℝ q2 (Cash.Proof.node q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre u 1 Cash.Proof.eps)))
                                                             have q10 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q8 q3 q9) hvpos
                                                             have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                             let q13 := Cash.Proof.pre r⁻¹ 1 Cash.Proof.eps
                                                             have q14 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q13)
                                                             have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (r⁻¹)) q12 q14
                                                             have q17 := fun (q11 : 0 < r⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q15 q11
                                                             have q19 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 r) q19
                                                             let q21 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps)
                                                             have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q20 (@Cash.Proof.azl ℝ q2 q21)
                                                             have q24 := fun (q18 : r ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 q18
                                                             have q25 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 r))
                                                             have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 r) q3 (@Cash.Proof.azr ℝ q2 q6)
                                                             have q28 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q27 hr
                                                             have q29 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q31 := fun (q26 : Cash.Proof.Holds Cash.Proof.Kind.ge q21) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q26 q28 q29)
                                                             have q32 := Or.resolve_right (Or.imp q17 q24 (And.left q25)) q31
                                                             have q33 := Cash.Proof.preL r _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q13)
                                                             have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
                                                             have q35 := Cash.Proof.preL u _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q13)
                                                             have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q35 rfl
                                                             have q37 := Cash.Proof.mulL _ _ _ _ _ _ q34 q36 (@Cash.Proof.aj ℝ _ _ _)
                                                             have q40 := fun (q38 : r = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q22 q38
                                                             have q42 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre r 1 q13) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ r _ q6 _ _ (@Cash.Proof.normAtom ℝ q2 r) (@Cash.Proof.normAtom ℝ q2 (r⁻¹)) q34) q42
                                                             have q44 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre r 1 q13))
                                                             have q45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q43 q44
                                                             have q47 := fun (q41 : r * r⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q45 q41
                                                             have q50 := fun (q48 : Cash.Proof.Holds Cash.Proof.Kind.eq q21) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q48 q28 q29)
                                                             have q51 := Or.resolve_left (Or.imp q40 q47 (And.right (And.right q25))) q50
                                                             have q52 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q53 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q52
                                                             have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
                                                             have q55 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 u) (@Cash.Proof.normAtom ℝ q2 (r⁻¹)) q54
                                                             have q56 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre u 1 q13)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                             have q57 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q2 u r) q55) q53 q56
                                                             have q61 := fun (q1 : ¬u / r ≤ 1) => have q58 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q57 (Cash.Proof.negLE _ _ _ q1) :); have q59 := (Cash.Proof.hadd _ _ _ _ _ q51 q58
                                                               (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q52 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                               have q60 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q10 q32 q37) q59 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q42
                                                               (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q60 :)
                                                             exact Classical.byContradiction q61), ?_⟩
  rw [smul_add, smul_smul, smul_smul, show r*(u/r) = u by (set_option backward.isDefEq.respectTransparency false in
                                                           let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                           let q4 := Cash.Proof.pre r⁻¹ 1 Cash.Proof.eps
                                                           have q5 := Cash.Proof.preL u _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q4)
                                                           have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q5 rfl
                                                           have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 u) (@Cash.Proof.normAtom ℝ q3 (r⁻¹)) q6
                                                           have q8 := Cash.Proof.preL r _ _ _ 1 (@Cash.Proof.epsL ℝ q3 (Cash.Proof.pre u 1 q4))
                                                           have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
                                                           have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r) (Eq.trans (@Cash.Rules.div_rule ℝ q3 u r) q7) q9
                                                           let q11 := Cash.Proof.pre r 1 (Cash.Proof.pre u 1 q4)
                                                           have q12 := @Cash.Proof.cLeaf ℝ q3 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 u) (Cash.Proof.normNeg _ _ _ q10 q12) (@Cash.Proof.aj ℝ _ _ _)
                                                           have q14 := fun (q2 : Cash.Proof.cmp Cash.Proof.Kind.gt (r * (u / r)) u) => Cash.Proof.certify _ _ _ _ q13 q2
                                                           let q16 := Cash.Proof.pre u 1 Cash.Proof.eps
                                                           have q17 := @Cash.Proof.cLeaf ℝ q3 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 u) q17
                                                           have q19 := Cash.Proof.normSub _ _ _ _ _ q10 q18 (@Cash.Proof.ajs ℝ _ _ _)
                                                           have q20 := fun (q15 : Cash.Proof.cmp Cash.Proof.Kind.gt u (r * (u / r))) => Cash.Proof.certify _ _ _ _ q19 q15
                                                           let q23 := Cash.Proof.pre r 1 Cash.Proof.eps
                                                           have q24 := @Cash.Proof.cLeaf ℝ q3 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 r) q24
                                                           have q26 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q23)
                                                           have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q25 q26
                                                           have q29 := fun (q22 : r = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q27 q22
                                                           have q31 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre r 1 q4) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q32 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ r _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r) (@Cash.Proof.normAtom ℝ q3 (r⁻¹)) (@Cash.Proof.mLeaf ℝ _ q23 q4 _ _ _ _
                                                             (@Cash.Proof.preL ℝ _ r _ q4 q4 1 (@Cash.Proof.epsL ℝ q3 q4)) rfl)) q31
                                                           have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q32 (@Cash.Proof.aj ℝ _ _ _)
                                                           have q35 := fun (q30 : r * r⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q33 q30
                                                           have q36 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 r))
                                                           have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                           have q39 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q23)
                                                           have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r) q38 q39
                                                           have q41 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q40 hr
                                                           have q42 := @Cash.Proof.cLeaf ℝ q3 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                           have q44 := fun (q37 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q23)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q37 q41 q42)
                                                           have q45 := Or.resolve_left (Or.imp q29 q35 (And.right (And.right q36))) q44
                                                           have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q16) rfl
                                                           have q47 := Cash.Proof.preR u _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q4)
                                                           have q48 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL r _ _ _ 1 q47) rfl
                                                           have q49 := Cash.Proof.mulL _ _ _ _ _ _ q46 q48 (@Cash.Proof.aj ℝ _ _ _)
                                                           have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q16) rfl
                                                           have q51 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q11) (@Eq.refl Bool true)
                                                           have q52 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q16) (Cash.Proof.leaf ⟨1, 0, 0⟩ q11)
                                                           have q53 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q45 q49) (Cash.Proof.mulL _ _ _ _ _ _ q50 q51 q52)
                                                           have q55 := fun (q21 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11))) =>
                                                             have q54 := (Cash.Proof.hadd _ _ _ _ _ q21 q53 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q17 (@Cash.Proof.cLeaf ℝ _ q11 _ _ (@Eq.refl Bool true))
                                                             (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q54 :)
                                                           have q58 := fun (q1 : ¬r * (u / r) = u) => have q56 := (Or.resolve_left (Or.imp q14 q20 (Cash.Proof.neCases _ _ _ q1)) q55 :); have q57 := (Cash.Proof.hadd _ _ _ _ _ q56
                                                             (Cash.Proof.heqMul _ _ _ q45 q49) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q16 _ _ (@Eq.refl Bool true)) q12 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :);
                                                             (Cash.Proof.hfalse q57 :)
                                                           exact Classical.byContradiction q58), show r*(1-u/r) = r-u by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                          let q2 := r * (1 - u / r)
                                                                                                                          let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                                                          let q5 := Cash.Proof.pre r⁻¹ 1 Cash.Proof.eps
                                                                                                                          have q6 := Cash.Proof.preL u _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q5)
                                                                                                                          have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
                                                                                                                          have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 u) (@Cash.Proof.normAtom ℝ q4 (r⁻¹)) q7
                                                                                                                          let q9 := Cash.Proof.pre u 1 q5
                                                                                                                          have q10 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                          have q11 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 u r) q8) q10
                                                                                                                          have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q11 (@Cash.Proof.aj ℝ _ _ _)
                                                                                                                          let q13 := Cash.Proof.pre r 1 Cash.Proof.eps
                                                                                                                          have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q13) rfl
                                                                                                                          have q15 := Cash.Proof.preL r _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q9)
                                                                                                                          have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q15 rfl
                                                                                                                          let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
                                                                                                                          let q18 := Cash.Proof.pre r 1 q9
                                                                                                                          let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
                                                                                                                          have q20 := Cash.Proof.mulR _ _ _ _ _ _ q14 q16 (@Cash.Proof.ajs ℝ q4 q17 q19)
                                                                                                                          have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 r) q12 q20
                                                                                                                          have q22 := @Cash.Proof.cLeaf ℝ q4 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                          have q23 := @Cash.Proof.cLeaf ℝ q4 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                          let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ q18
                                                                                                                          let q25 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
                                                                                                                          have q26 := @Cash.Proof.both ℝ _ q19 q17 q24 q25 Cash.Proof.z Cash.Proof.z Cash.Proof.z q22 q23
                                                                                                                            (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                                                                          let q27 := Cash.Proof.pre u 1 Cash.Proof.eps
                                                                                                                          have q28 := @Cash.Proof.cLeaf ℝ q4 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                          have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 u) q28
                                                                                                                          let q30 := Cash.Proof.leaf ⟨0, 1, 0⟩ q27
                                                                                                                          have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 r) q29 (@Cash.Proof.ajs ℝ q4 q17 q30)
                                                                                                                          have q32 := @Cash.Proof.right1 ℝ _ q24 q25 q17 Cash.Proof.z q24 q23 (@Cash.Proof.azr ℝ q4 q24)
                                                                                                                          let q33 := Cash.Proof.node q30 q24
                                                                                                                          have q34 := @Cash.Proof.left1 ℝ _ q30 q17 (Cash.Proof.node q24 q25) q24 q33 q32 (@Cash.Proof.aj ℝ q4 q30 q24)
                                                                                                                          have q35 := Cash.Proof.normSub _ _ _ _ _ q31 (Cash.Proof.normNeg _ _ _ q21 q26) q34
                                                                                                                          have q36 := fun (q3 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 (r - u)) => Cash.Proof.certify _ _ _ _ q35 q3
                                                                                                                          have q38 := @Cash.Proof.cLeaf ℝ q4 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                          have q39 := Cash.Proof.both _ _ _ _ _ _ _ q38 q23 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                                                                          have q40 := @Cash.Proof.left1 ℝ _ q19 q17 q25 Cash.Proof.z q19 q23 (@Cash.Proof.azr ℝ q4 q19)
                                                                                                                          let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
                                                                                                                          let q42 := Cash.Proof.node q41 q19
                                                                                                                          have q43 := @Cash.Proof.right1 ℝ _ q41 q25 (Cash.Proof.node q19 q17) q19 q42 q40 (@Cash.Proof.aj ℝ q4 q41 q19)
                                                                                                                          have q44 := Cash.Proof.normSub _ _ _ _ _ q21 (Cash.Proof.normNeg _ _ _ q31 q39) q43
                                                                                                                          have q45 := fun (q37 : Cash.Proof.cmp Cash.Proof.Kind.gt (r - u) q2) => Cash.Proof.certify _ _ _ _ q44 q37
                                                                                                                          have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 r) q23
                                                                                                                          have q49 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q48 (@Cash.Proof.azl ℝ q4 q25)
                                                                                                                          have q51 := fun (q47 : r = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q49 q47
                                                                                                                          have q53 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre r 1 q5) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                          have q54 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ r _ q17 _ _ (@Cash.Proof.normAtom ℝ q4 r)
                                                                                                                            (@Cash.Proof.normAtom ℝ q4 (r⁻¹)) (@Cash.Proof.mLeaf ℝ _ q13 q5 _ _ _ _ (@Cash.Proof.preL ℝ _ r _ q5 q5 1
                                                                                                                            (@Cash.Proof.epsL ℝ q4 q5)) rfl)) q53
                                                                                                                          have q55 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q54 (@Cash.Proof.aj ℝ _ _ _)
                                                                                                                          have q57 := fun (q52 : r * r⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q55 q52
                                                                                                                          have q58 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 r))
                                                                                                                          have q60 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                                                                          have q61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 r) q60 (@Cash.Proof.azr ℝ q4 q17)
                                                                                                                          have q62 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q61 hr
                                                                                                                          have q63 := @Cash.Proof.cLeaf ℝ q4 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                          have q65 := fun (q59 : Cash.Proof.Holds Cash.Proof.Kind.eq q25) => Cash.Proof.hfalse
                                                                                                                            (Cash.Proof.hadd _ _ _ _ _ q59 q62 q63)
                                                                                                                          have q66 := Or.resolve_left (Or.imp q51 q57 (And.right (And.right q58))) q65
                                                                                                                          have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q27) rfl
                                                                                                                          have q68 := Cash.Proof.preR u _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q5)
                                                                                                                          have q69 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL r _ _ _ 1 q68) rfl
                                                                                                                          have q70 := Cash.Proof.mulL _ _ _ _ _ _ q67 q69 (@Cash.Proof.aj ℝ q4 q41 q19)
                                                                                                                          have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q27) rfl
                                                                                                                          have q72 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q18)
                                                                                                                            (@Eq.refl Bool true)
                                                                                                                          have q73 := @Cash.Proof.mulL ℝ _ q41 q19 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q30 q24 q33 q71 q72
                                                                                                                            (@Cash.Proof.aj ℝ q4 q30 q24)
                                                                                                                          have q74 := @Cash.Proof.heqMul ℝ _ q42 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q33
                                                                                                                            (Cash.Proof.heqMul _ _ _ q66 q70) q73
                                                                                                                          have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q27) rfl
                                                                                                                          have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q18) rfl
                                                                                                                          have q77 := @Cash.Proof.mulL ℝ _ q30 q24 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q41 q19 q42 q75 q76
                                                                                                                            (@Cash.Proof.aj ℝ q4 q41 q19)
                                                                                                                          have q78 := @Cash.Proof.heqMul ℝ _ q33 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q42 q74 q77
                                                                                                                          have q79 := @Cash.Proof.cLeaf ℝ q4 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                          have q80 := Cash.Proof.both _ _ _ _ _ _ _ q38 q79 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                                                                          have q82 := fun (q46 : Cash.Proof.Holds Cash.Proof.Kind.gt q33) => Cash.Proof.hfalse
                                                                                                                            (Cash.Proof.hadd _ _ _ _ _ q46 q78 q80)
                                                                                                                          have q84 := Cash.Proof.both _ _ _ _ _ _ _ q28 q22 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                                                                          have q86 := fun (q1 : ¬q2 = r - u) => have q83 := (Or.resolve_left (Or.imp q36 q45
                                                                                                                            (Cash.Proof.neCases _ _ _ q1)) q82 :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q83 q74 q84) :)
                                                                                                                          exact Classical.byContradiction q86)]

  apply le_of_tendsto_of_tendsto'
    ((s.limit (ha.mul (.pow hk x))).add (hk.mul_const g))
    (s.limit (ha.mul ((Rate.pow tu y).mul (.pow tv z))))
  intro n
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _ _
   let q2 := P.ρ n
   let q3 := raw s (a n * x ^ k n)
   let q4 := raw s (a n * (y ^ i n * z ^ j n))
   let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q7 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
   have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q6 q7
   have q9 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q8 (@Market.ρpos V S P n)
   have q10 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre g 1 Cash.Proof.eps)
   have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast (k n)) _ _ _ 1 q10) rfl
   have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast (k n))) (@Cash.Proof.normAtom ℝ q5 g) q11
   have q13 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q12 (@Cash.Proof.aj ℝ _ _ _)
   let q14 := Cash.Proof.pre (Nat.cast (k n)) 1 (Cash.Proof.pre g 1 Cash.Proof.eps)
   have q15 := @Cash.Proof.cLeaf ℝ q5 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q16 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q17 := @Cash.Proof.cLeaf ℝ q5 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q18 := Cash.Proof.both _ _ _ _ _ _ _ q17 q15 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   let q19 := Cash.Proof.pre q4 1 Cash.Proof.eps
   let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
   let q21 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
   have q22 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q16) (Cash.Proof.node q20 q21)
   have q23 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q20 q21) q22
   have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) (Cash.Proof.normNeg _ _ _ q13 q18) q23
   have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 (hh n)
   have q26 := @Cash.Proof.preL ℝ _ q2 Cash.Proof.eps q19 q19 1 (@Cash.Proof.epsL ℝ q5 q19)
   have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 (@Eq.refl Bool true)
   have q28 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q14)
   have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q28 rfl
   let q30 := Cash.Proof.pre q2 1 q19
   let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
   let q32 := Cash.Proof.pre q2 1 q14
   let q33 := Cash.Proof.leaf ⟨0, 1, 0⟩ q32
   have q34 := Cash.Proof.mulR _ _ _ _ _ _ q27 q29 (@Cash.Proof.ajs ℝ q5 q31 q33)
   have q35 := @Cash.Proof.preL ℝ _ q2 Cash.Proof.eps q16 q16 1 (@Cash.Proof.epsL ℝ q5 q16)
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q35 (@Eq.refl Bool true)
   let q37 := Cash.Proof.pre q2 1 q16
   have q38 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q37) (Cash.Proof.node q33 q31)
   have q39 := Cash.Proof.hmul _ _ _ _ _ q9 q25 (Cash.Proof.mulR _ _ _ _ _ _ q36 q34 q38)
   have q40 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Nat.cast (k n)) 1 Cash.Proof.eps)
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q40) rfl
   have q42 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 (Nat.cast (k n))) q41
   have q43 := Cash.Proof.preL q2 _ _ _ 1 (Cash.Proof.preL (Nat.cast (k n)) _ _ _ 1 q10)
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 rfl
   have q45 := Cash.Proof.normMul _ _ _ _ _ q42 (@Cash.Proof.normAtom ℝ q5 g) q44
   have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
   let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ q37
   have q48 := @Cash.Proof.normMul ℝ _ q2 q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) q47 (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 q3) q46
   let q49 := Cash.Proof.leaf ⟨1, 0, 0⟩ q32
   have q50 := Cash.Proof.normAdd _ _ _ _ _ q48 q45 (@Cash.Proof.ajs ℝ q5 q47 q49)
   have q51 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 q4) q27
   have q52 := @Cash.Proof.cLeaf ℝ q5 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q53 := Cash.Proof.leaf ⟨0, 1, 0⟩ q30
   have q54 := @Cash.Proof.normNeg ℝ _ (q2 * q4) q31 q53 q51 q52
   have q55 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q49 q53) q47
   have q56 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q49 q53) q55
   have q59 := fun (q1 : ¬q2 * q3 + q2 * Nat.cast (k n) * g ≤ q2 * q4) => have q57 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q50 q54 q56) (@Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q58 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q39 q57 (@Cash.Proof.both ℝ _ _ _ _ q47 _ _ _ (@Cash.Proof.both ℝ _ q33 q31 q49 q53 _ _ _ (@Cash.Proof.cLeaf ℝ _ q32 _ _ (@Eq.refl Bool true)) q52
     (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q37 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q58 :)
   exact Classical.byContradiction q59)

lemma Stable.equal {x y : Goods S K} {g : ℝ}
    (hp : s.Stable p)
    (h : ∀ a, s.raw (a*x) = s.raw (a*y) + g) :
    p x = p y + g := by
  have h1 := hp.binary (x := x) (g := -g) (y := y) (z := y) (fun a => by (set_option backward.isDefEq.respectTransparency false in
                                                                          rename_i qi1 _ _
                                                                          let q2 := raw s (a * y)
                                                                          let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                          have q4 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) q4
                                                                          have q6 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (max q2 q2) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                            (Cash.Proof.pre q2 1 Cash.Proof.eps))
                                                                          have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (max q2 q2)) q5 q6
                                                                          have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (And.left (@Cash.Rules.max_rule ℝ q3 q2 q2))
                                                                          have q9 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre g 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 g) q9
                                                                          have q11 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (raw s (a * x))) q10 (@Cash.Proof.ajs ℝ _ _ _)
                                                                          have q12 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (max q2 q2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (max q2 q2)) q12
                                                                          have q14 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (raw s
                                                                            (a * x)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (max q2 q2) 1 Cash.Proof.eps))
                                                                          have q16 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) (@Cash.Proof.normAtom ℝ q3 g) (@Cash.Proof.ajs ℝ _ _ _)
                                                                          have q17 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (raw s (a * x)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (raw s (a * x))) q17
                                                                          have q19 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (raw s
                                                                            (a * x)) 1 Cash.Proof.eps))
                                                                          have q20 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (raw s
                                                                            (a * x)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
                                                                          have q21 := Cash.Proof.normSub _ _ _ _ _ q16 q18 (Cash.Proof.left0 _ _ _ _ _ q19 q20)
                                                                          have q22 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q21 (h a)
                                                                          have q25 := fun (q1 : ¬raw s (a * x) + -g ≤ max q2 q2) => have q15 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q11 q13 q14)
                                                                            (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q23 := (Cash.Proof.hadd _ _ _ _ _ q15 q22 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                                            (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q17 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.azl ℝ _ _)) :);
                                                                            have q24 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q23 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q12 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                                            (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q24 :)
                                                                          exact Classical.byContradiction q25))
  have h2 := hp.binary (x := y) (g := g) (y := x) (z := x) (fun a => by (set_option backward.isDefEq.respectTransparency false in
                                                                         rename_i qi1 _ _
                                                                         let q2 := raw s (a * x)
                                                                         let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                         have q4 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) q4
                                                                         have q6 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (max q2 q2) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                           (Cash.Proof.pre q2 1 Cash.Proof.eps))
                                                                         have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (max q2 q2)) q5 q6
                                                                         have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (And.left (@Cash.Rules.max_rule ℝ q3 q2 q2))
                                                                         have q9 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (raw s (a * y))) (@Cash.Proof.normAtom ℝ q3 g) (@Cash.Proof.ajs ℝ _ _ _)
                                                                         have q10 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (max q2 q2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (max q2 q2)) q10
                                                                         have q12 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (raw s
                                                                           (a * y)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (max q2 q2) 1 Cash.Proof.eps))
                                                                         have q14 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ q2 _ _ _ q9 q5 (@Cash.Proof.aj ℝ _ _ _)) (h a)
                                                                         have q15 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre q2 1 Cash.Proof.eps)
                                                                         have q16 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                                                                         have q17 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre g 1 Cash.Proof.eps)
                                                                         have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q17 rfl
                                                                         have q19 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (raw s (a * y)) 1 Cash.Proof.eps)
                                                                         have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q19 rfl
                                                                         have q21 := Cash.Proof.mulL _ _ _ _ _ _ q18 q20 (@Cash.Proof.aj ℝ _ _ _)
                                                                         have q22 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (raw s
                                                                           (a * y)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
                                                                         have q23 := Cash.Proof.heqMul _ _ _ q14 (Cash.Proof.mulL _ _ _ _ _ _ q21 q16 q22)
                                                                         have q26 := fun (q1 : ¬raw s (a * y) + g ≤ max q2 q2) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q9 q11 q12)
                                                                           (Cash.Proof.negLE _ _ _ q1) :); have q24 := (Cash.Proof.hadd _ _ _ _ _ q13 q23 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                                           (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.azl ℝ _ _)) :);
                                                                           have q25 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q24 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q10 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :);
                                                                           (Cash.Proof.hfalse q25 :)
                                                                         exact Classical.byContradiction q26))
  (set_option backward.isDefEq.respectTransparency false in
   let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q4 := Cash.Proof.pre (p x) 1 Cash.Proof.eps
   have q5 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (p x)) q5
   let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (p y) 1 Cash.Proof.eps)
   let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps)
   have q9 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (p y)) (@Cash.Proof.normAtom ℝ q3 g) (@Cash.Proof.ajs ℝ q3 q7 q8)
   let q10 := Cash.Proof.node q8 q7
   let q11 := Cash.Proof.leaf ⟨0, 1, 0⟩ q4
   have q12 := Cash.Proof.normSub _ _ _ _ _ q9 q6 (@Cash.Proof.aj ℝ q3 q10 q11)
   have q13 := fun (q2 : Cash.Proof.cmp Cash.Proof.Kind.gt (p x) (p y + g)) => @Cash.Proof.certify _ q3 _ _ _ _ q12 q2
   have q15 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre g 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (p y) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q17 := Cash.Proof.both _ _ _ _ _ _ _ q15 q16 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
   let q19 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (p y) 1 Cash.Proof.eps))
   have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (p x)) (Cash.Proof.normNeg _ _ _ q9 q17) (@Cash.Proof.ajs ℝ q3 q18 q19)
   have q21 := fun (q14 : Cash.Proof.cmp Cash.Proof.Kind.gt (p y + g) (p x)) => Cash.Proof.certify _ _ _ _ q20 q14
   let q24 := Cash.Proof.pre (max (p x) (p x)) 1 Cash.Proof.eps
   have q25 := @Cash.Proof.cLeaf ℝ q3 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (max (p x) (p x))) q25
   let q27 := Cash.Proof.leaf ⟨0, 1, 0⟩ q24
   have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (p x)) q26 (@Cash.Proof.aj ℝ q3 q18 q27)
   have q30 := fun (q23 : max (p x) (p x) = p x) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q28 q23
   have q31 := And.right (@Cash.Rules.max_rule ℝ q3 (p x) (p x))
   have q33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q19 _ (@Cash.Proof.normAtom ℝ q3 (max (p x) (p x))) (Cash.Proof.normNeg _ _ _ q9 q17) (@Cash.Proof.ajs ℝ _ _ q19)) h2
   let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
   have q35 := Cash.Proof.both _ _ _ _ _ _ _ q17 (@Cash.Proof.aj ℝ q3 q11 q34) (@Cash.Proof.azl ℝ q3 (Cash.Proof.node q11 q34))
   have q36 := @Cash.Proof.cLeaf ℝ q3 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q37 := Cash.Proof.both _ _ _ _ _ _ _ q5 q36 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q42 := fun (q22 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q10 q11)) => have q39 := (fun (q32 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q18 q27)) =>
     have q38 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q32 (Cash.Proof.hadd _ _ _ _ _ q22 q33 q35) q37 :); (Cash.Proof.hfalse q38 :) :); have q40 := (Or.resolve_left (Or.imp q30 q30 (And.right q31)) q39 :);
     have q41 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q40 (Cash.Proof.hadd _ _ _ _ _ q22 q33 q35) q37 :); (Cash.Proof.hfalse q41 :)
   let q45 := Cash.Proof.pre (max (p y) (p y)) 1 Cash.Proof.eps
   have q46 := @Cash.Proof.cLeaf ℝ q3 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q47 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (max (p y) (p y))) q46
   let q48 := Cash.Proof.leaf ⟨0, 1, 0⟩ q45
   have q49 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (p y)) q47 (@Cash.Proof.aj ℝ q3 q7 q48)
   have q51 := fun (q44 : max (p y) (p y) = p y) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q49 q44
   have q52 := And.right (@Cash.Rules.max_rule ℝ q3 (p y) (p y))
   have q54 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre g 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q55 := Cash.Proof.both _ _ _ _ _ _ _ q54 q5 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q56 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ q18 _ _ (@Cash.Proof.normAtom ℝ q3 (p x)) (@Cash.Proof.normNeg ℝ _ g q8 _ (@Cash.Proof.normAtom ℝ q3 g) q15) (@Cash.Proof.ajs ℝ _ q18 _)) q55
   let q57 := Cash.Proof.leaf ⟨1, 0, 0⟩ q45
   have q58 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q57 q11) (@Cash.Proof.aj ℝ q3 q8 (Cash.Proof.node q11 q57))
   have q59 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (max (p y) (p y))) q56 q58
   have q60 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q59 h1
   have q64 := fun (q43 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q19 q18)) => have q63 := (fun (q53 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q7 q48)) => have q61 := (Cash.Proof.hadd _ _ _ _ _ q43 q53
     (@Cash.Proof.both ℝ _ q19 q18 q7 q48 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q7 _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ q18 q48) (@Cash.Proof.aj ℝ _ _ _)) :);
     have q62 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q60 q61 (@Cash.Proof.both ℝ _ q8 _ _ _ _ _ _ q15 (@Cash.Proof.both ℝ _ q11 q57 q18 q48 _ _ _ (@Cash.Proof.cLeaf ℝ _ q4 _ _ rfl) q46 (@Cash.Proof.azl ℝ q3 Cash.Proof.z))
     (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q62 :) :); (Or.elim (Or.imp q51 q51 (And.right q52)) q63 q63 :)
   have q66 := fun (q1 : ¬p x = p y + g) => Or.elim (Or.imp q13 q21 (Cash.Proof.neCases _ _ _ q1)) q42 q64
   exact Classical.byContradiction q66)

lemma Stable.smul (hp : s.Stable p) [Finite X] (L : Layout S X)
    {T : X → K} (ht : T ≠ 0) {z : K} (hz : z ≠ 0) :
    p (pack L (smul_ne_zero hz ht)) = p (pack L ht) + s.k * log (s.v z) := by
  refine hp.equal (fun a => ?_)
  obtain ⟨Y,_,N,W,hw,rfl⟩ := presentation a
  let := Fintype.ofFinite X
  rw [pack_mul, pack_mul, raw_pack, raw_pack,
    show tmul W (z • T) = z • tmul W T by ext; simp [mul_left_comm]]
  exact s.q_smul _ (tmul_ne_zero hw ht) hz


lemma Stable.add (hp : s.Stable p) [Finite X] (L : Layout S X)
    {T U : X → K} (ht : T ≠ 0) (hu : U ≠ 0) (ha : T + U ≠ 0) :
    p (pack L ha) ≤ max (p (pack L ht)) (p (pack L hu)) + P.fee := by
  rw [← sub_le_iff_le_add, sub_eq_add_neg]
  refine hp.binary (fun a => ?_)
  obtain ⟨Y,_,N,W,hw,rfl⟩ := presentation a
  let := Fintype.ofFinite X
  have e : tmul W (T+U) = tmul W T + tmul W U := by ext; simp [mul_add]
  rw [pack_mul,pack_mul,pack_mul,raw_pack,raw_pack,raw_pack,e,← sub_eq_add_neg,
    sub_le_iff_le_add]
  exact s.q_add _ (tmul_ne_zero hw ht) (tmul_ne_zero hw hu)
    (e ▸ tmul_ne_zero hw ha)


omit [Fintype V] [Nonempty V] in
private lemma log_small {k : ℕ → ℕ} {r}
    (hk : Tendsto (fun n => P.ρ n * k n) P.ultra (𝓝 r)) :
    Tendsto (fun n => P.ρ n * log (k n+1)) P.ultra (𝓝 0) := by
  have h := (P.ρsmall.mul (hk.add P.ρsmall)).sqrt.const_mul 2
  simp only [zero_mul,Real.sqrt_zero,mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => mul_nonneg (P.ρpos n).le (Real.log_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                                                             let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                             have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                             let q4 : ℝ := Cash.Proof.pre (Nat.cast (k n)) 1 Cash.Proof.eps
                                                             have q5 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                                             have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast (k n))) q3 q5
                                                             have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (@Cash.Rules.natNonneg ℝ q2 (k n))
                                                             have q8 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q9 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                                             have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast (k n)))
                                                               (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q4 _ _ rfl)
                                                               (@Cash.Proof.azl ℝ q2 Cash.Proof.z))) (Cash.Proof.right0 _ _ _ _ _ q8 q9)
                                                             have q12 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q14 := fun (q1 : @Not (@LE.le ℝ _ 1 (Nat.cast (k n) + 1))) => have q11 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q10 (Cash.Proof.negLE _ _ _ q1) :);
                                                               (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q7 q11 q12) :)
                                                             exact Classical.byContradiction q14)))) ?_
  intro n
  have l := Real.log_le_rpow_div (x := k n+1) (by (set_option backward.isDefEq.respectTransparency false in
                                                   let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                   have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                   let q4 : ℝ := Cash.Proof.pre (Nat.cast (k n)) 1 Cash.Proof.eps
                                                   have q5 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                                   have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast (k n))) q3 q5
                                                   have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (@Cash.Rules.natNonneg ℝ q2 (k n))
                                                   have q8 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q9 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q10 := Cash.Proof.both _ _ _ _ _ _ _ q8 q9 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                   have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast (k n))) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q10
                                                   have q12 := @Cash.Proof.azl ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q4))
                                                   have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q11 q12
                                                   have q15 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                                   have q18 := fun (q1 : @Not (@LE.le ℝ _ 0 (Nat.cast (k n) + 1))) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 (Cash.Proof.negLE _ _ _ q1) :);
                                                     have q16 := (Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q14 (Cash.Proof.right0 _ _ _ _ _ q8 q15) :);
                                                     have q17 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q16 q9 :); (Cash.Proof.hfalse q17 :)
                                                   exact Classical.byContradiction q18)) (ε := 1/2) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                         let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                                         have q4 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                                         have q5 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q4
                                                                                                         have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                                         have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q5 q6
                                                                                                         have q8 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                                                                         have q9 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 1 2) q7) q8
                                                                                                         have q10 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps)
                                                                                                         have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q9 q10
                                                                                                         have q13 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q6
                                                                                                         have q14 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                                                                         have q16 := fun (q1 : @Not (@LT.lt ℝ _ 0 (1 / 2))) => have q12 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11
                                                                                                           (Cash.Proof.negLT _ _ _ q1) :); have q15 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q12 q13 q14 :); (Cash.Proof.hfalse q15 :)
                                                                                                         exact Classical.byContradiction q16))
  rw [← Real.sqrt_eq_rpow] at l
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := P.ρ n
   let q3 : ℝ := Nat.cast (k n) + 1
   let q4 := log q3
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q6 := q2 * (q2 * Nat.cast (k n) + q2)
   let q7 := √q6
   let q8 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q10 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
   have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) q9 q10
   have q12 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 (@Market.ρpos V S P n)
   have q14 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q15 : ℝ := Cash.Proof.pre (Nat.cast (k n)) 1 Cash.Proof.eps
   have q16 := @Cash.Proof.cLeaf ℝ q8 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q17 := Cash.Proof.both _ _ _ _ _ _ _ q14 q16 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q17
   let q19 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
   have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q18 (@Cash.Proof.azl ℝ q8 q19)
   have q22 := fun (q13 : q3 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q20 q13
   let q24 := √q3
   have q26 := fun (q23 : 0 < q24) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q24 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q24) q9 (@Cash.Proof.azr ℝ _ _)) q23
   have q27 := And.right (And.right (And.right (Cash.Rules.realSqrt q3)))
   have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q30 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15)
   have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (Nat.cast (k n))) q29 q30
   have q32 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q31 (@Cash.Rules.natNonneg ℝ q8 (k n))
   have q33 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q15)
   have q34 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 0⟩) rfl) q32 q33
   have q35 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q36 := @Cash.Proof.cLeaf ℝ q8 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q37 := Cash.Proof.both _ _ _ _ _ _ _ q35 q36 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q39 := fun (q28 : Cash.Proof.Holds Cash.Proof.Kind.ge q19) => have q38 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q28 q34 q37 :); (Cash.Proof.hfalse q38 :)
   have q40 := Or.resolve_left (Or.imp q22 q26 (And.right q27)) q39
   let q41 := Cash.Proof.pre q24 1 Cash.Proof.eps
   have q42 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q41)
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 (@Eq.refl Bool true)
   let q44 := q7 ^ 2
   have q45 := @And.left (0 ≤ q7) (q6 ≤ q44 ∧ (q6 < 0 ∨ q44 = q6) ∧ (q7 = 0 ∨ 0 < q6) ∧ (q6 ≤ 0 ∨ 0 < q7)) (Cash.Rules.realSqrt q6)
   have q46 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q7 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q7) q9 (@Cash.Proof.azr ℝ _ _)) q45
   have q47 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q12 q40 q43) q46 (@Cash.Proof.aj ℝ _ _ _)
   let q48 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q49 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q48)
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 (@Eq.refl Bool true)
   have q51 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) (@Cash.Proof.normAtom ℝ q8 q4) q50
   let q52 := Cash.Proof.pre q7 1 Cash.Proof.eps
   have q53 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q52) (@Eq.refl Bool true)
   have q54 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 2) (@Cash.Proof.normAtom ℝ q8 q7) q53
   have q55 := @Cash.Proof.cLeaf ℝ q8 q52 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q56 := Cash.Proof.normSub _ _ _ _ _ q51 (Cash.Proof.normNeg _ _ _ q54 q55) (@Cash.Proof.aj ℝ _ _ _)
   have q58 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q52) (@Eq.refl Bool true)
   let q59 := Cash.Proof.pre q2 1 q48
   have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q8 q59) (@Eq.refl Bool true)
   have q61 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 1⟩ q59) (Cash.Proof.leaf ⟨0, 1, 0⟩ q52)
   have q63 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q64 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q8 2) q63
   have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q66 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) q64 q65
   have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q68 := Cash.Proof.invConst _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q8 1 2) q66) q67
   have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q41) (@Eq.refl Bool true)
   let q70 := Cash.Proof.leaf ⟨2, 0, 0⟩ q41
   have q71 := @Cash.Proof.normMul ℝ _ q24 ((1 / 2)⁻¹) (Cash.Proof.leaf ⟨1, 0, 0⟩ q41) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q70 (@Cash.Proof.normAtom ℝ q8 q24) q68 q69
   have q72 := Eq.trans (@Cash.Rules.div_rule ℝ q8 q24 (1 / 2)) q71
   have q73 := @Cash.Proof.cLeaf ℝ q8 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q74 := Cash.Proof.leaf ⟨0, 1, 0⟩ q48
   have q75 := @Cash.Proof.normNeg ℝ _ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q48) q74 (@Cash.Proof.normAtom ℝ q8 q4) q73
   have q76 := Cash.Proof.normSub _ _ _ _ _ q72 q75 (@Cash.Proof.ajs ℝ q8 q70 q74)
   have q77 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q76 l
   have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q49 rfl
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q42 rfl
   let q80 := Cash.Proof.pre q2 1 q41
   have q81 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q59) (Cash.Proof.leaf ⟨2, 0, 0⟩ q80)
   have q82 := Cash.Proof.hmul _ _ _ _ _ q12 q77 (Cash.Proof.mulR _ _ _ _ _ _ q78 q79 q81)
   have q83 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q59) rfl
   have q84 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q80) (@Eq.refl Bool true)
   have q85 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 1⟩ q59) (Cash.Proof.leaf ⟨1, 0, 0⟩ q80)
   have q86 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q82 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q83 q84 q85)
   have q88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preB ℝ _ q2 q41 q41 _ 1 1 (@Cash.Proof.preB ℝ _ q24 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps))) rfl
   have q89 := Cash.Proof.preR q7 _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q80)
   have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q89 (@Eq.refl Bool true)
   let q91 := Cash.Proof.pre q24 2 Cash.Proof.eps
   let q92 := Cash.Proof.pre q2 2 q91
   let q93 := Cash.Proof.pre q7 1 q80
   have q94 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q92) (Cash.Proof.leaf ⟨0, 1, 0⟩ q93)
   have q95 := @Cash.Proof.preL ℝ _ q7 Cash.Proof.eps q80 q80 1 (@Cash.Proof.epsL ℝ q8 q80)
   have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q95 (@Eq.refl Bool true)
   have q97 := Cash.Proof.preB q7 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
   have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q97 (@Eq.refl Bool true)
   let q99 := Cash.Proof.pre q7 2 Cash.Proof.eps
   have q100 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q93) (Cash.Proof.leaf ⟨0, 1, 0⟩ q99)
   have q101 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q88 q90 q94) (Cash.Proof.mulR _ _ _ _ _ _ q96 q98 q100) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q93 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.azl ℝ _ _))
   have q105 := fun (q103 : q3 < 0) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q20 q103
   have q107 := @Cash.Proof.cLeaf ℝ q8 q91 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q108 := Cash.Proof.preB q24 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
   have q109 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q108 rfl
   have q110 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q8 q24)
   have q111 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q110 q109) q107
   have q112 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (Nat.cast (k n))) (@Cash.Proof.normOne ℝ q8) (@Cash.Proof.ajs ℝ _ _ _)) q111 (@Cash.Proof.left0 ℝ _ _ _ _ _ _
     (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q114 := fun (q106 : q24 ^ 2 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q112 q106
   have q115 := And.left (And.right (And.right (Cash.Rules.realSqrt q3)))
   have q118 := fun (q116 : Cash.Proof.Holds Cash.Proof.Kind.gt q19) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q19 _ _ q116 q34 q37)
   let q119 := Cash.Proof.pre q2 2 Cash.Proof.eps
   have q120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q119) rfl
   have q121 := @Cash.Proof.preR ℝ _ q2 q91 Cash.Proof.eps q91 2 (@Cash.Proof.epsR ℝ q8 q91)
   have q122 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q121 (@Eq.refl Bool true)
   let q123 := Cash.Proof.leaf ⟨1, 0, 0⟩ q119
   let q124 := Cash.Proof.leaf ⟨0, 1, 0⟩ q92
   have q125 := Cash.Proof.mulL _ _ _ _ _ _ q120 q122 (@Cash.Proof.aj ℝ q8 q123 q124)
   have q126 := Cash.Proof.preR q2 _ _ _ 2 (@Cash.Proof.epsR ℝ q8 q15)
   have q127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q126 rfl
   let q128 := Cash.Proof.pre q2 2 q15
   let q129 := Cash.Proof.leaf ⟨1, 0, 0⟩ q128
   have q130 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q123 q124) q129
   have q131 := Cash.Proof.heqMul _ _ _ (Or.resolve_left (Or.imp q105 q114 q115) q118) (Cash.Proof.mulL _ _ _ _ _ _ q125 q127 q130)
   have q132 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q15)
   have q133 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q132 rfl
   have q134 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) (@Cash.Proof.normAtom ℝ q8 (Nat.cast (k n))) q133
   have q135 := Cash.Proof.normAdd _ _ _ _ _ q134 (@Cash.Proof.normAtom ℝ q8 q2) (@Cash.Proof.ajs ℝ _ _ _)
   have q136 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
   have q137 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q136 rfl
   have q138 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q8 q15)
   have q139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q138 rfl
   have q140 := Cash.Proof.mulR _ _ _ _ _ _ q137 q139 (@Cash.Proof.aj ℝ q8 q123 q129)
   have q141 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) q135 q140
   have q142 := @Cash.Proof.cLeaf ℝ q8 q119 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q143 := @Cash.Proof.cLeaf ℝ q8 q128 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q144 := Cash.Proof.leaf ⟨0, 1, 0⟩ q119
   let q145 := Cash.Proof.leaf ⟨0, 1, 0⟩ q128
   have q146 := @Cash.Proof.both ℝ _ q123 q129 q144 q145 Cash.Proof.z Cash.Proof.z Cash.Proof.z q142 q143 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 rfl
   have q148 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q8 q7)
   let q149 := Cash.Proof.leaf ⟨1, 0, 0⟩ q99
   have q150 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q144 q149) q145
   have q151 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q149 q144) q150
   have q152 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q148 q147) (Cash.Proof.normNeg _ _ _ q141 q146) q151
   have q153 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q152 (And.left (And.right (Cash.Rules.realSqrt q6)))
   have q154 := Cash.Proof.hadd _ _ _ _ _ q131 q153 (@Cash.Proof.both ℝ _ _ q129 _ q145 _ _ _ (@Cash.Proof.both ℝ _ q123 q124 q144 q149 _ _ _ q142 (@Cash.Proof.aj ℝ _ q124 q149) (@Cash.Proof.azl ℝ _ _)) q143 (@Cash.Proof.azr ℝ _ _))
   have q156 := fun (q1 : ¬q2 * q4 ≤ 2 * q7) => have q57 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q56 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q62 := (Cash.Proof.hmul _ _ _ _ _ q57 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl)
     (Cash.Proof.mulL _ _ _ _ _ _ q60 q58 q61) :); have q87 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q62 q86 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q59 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.azl ℝ _ _)) :); have q102 := (Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q47 q87 q101 :); have q155 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q102 q154
     (@Cash.Proof.both ℝ _ _ _ q124 q149 _ _ _ (@Cash.Proof.cLeaf ℝ _ q92 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q99 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q155 :)
   exact Classical.byContradiction q156)

lemma Stable.kernel (hp : s.Stable p) [Fintype S] [Nonempty S] [Fintype X] [Fintype Y]
    {L : Layout S X} {N : Layout S Y}
    {T : X → K} {U : Y → K} (ht : T ≠ 0) (hu : U ≠ 0)
    {f : X × Y → K} (hf : (L.prod N).Pure f)
    (h : ∀ x, ColumnBound s.v s.na 1 (fun y => f (x,y)))
    (hu' : ∀ y, U y = ∑ x, T x * f (x,y)) :
    p (pack N hu) ≤ p (pack L ht) := by
  rw [← bill_lot p, ← bill_lot p (pack L ht), ← add_zero (bill p _)]
  apply hp.one_way

  intro b hb r hr
  obtain ⟨a,ha⟩ := P.realize hb
  obtain ⟨k,hk⟩ := P.exists_rate hr.le
  rw [mul_zero,add_zero]
  let C := P.spread * (Fintype.card (X × Y) + bits Y * Fintype.card S : ℕ)
  have hlim := (s.limit (ha.mul (.pow hk (pack L ht)))).add ((log_small hk).const_mul C)
  rw [mul_zero,add_zero] at hlim
  apply le_of_tendsto_of_tendsto' (s.limit (ha.mul (.pow hk (pack N hu)))) hlim
  intro n
  obtain ⟨Z,_,R,W,hw,e⟩ := presentation (a n)
  rw [e, pack_pow, pack_pow, pack_mul, pack_mul, raw_pack, raw_pack]
  rw [mul_left_comm C, ← mul_add]
  exact mul_le_mul_of_nonneg_left (s.q_exchange ht hu hf h hu' (k n) R hw) (P.ρpos n).le

end Session
end OAI.NumberTheory.RankCircuits.PF
