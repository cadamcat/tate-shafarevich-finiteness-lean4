-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.PF.Dilation
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Split

/-!
# Convexity along rays
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]


open OAI.NumberTheory.ExtendedRiemannHypothesis Set

def defect {A : Type} (d : A → A → ℝ) (t : ℝ) (x y z : A) :=
  √((1-t) * d x z ^ 2 + t * d y z ^ 2 - t*(1-t) * d x y ^ 2)


variable {v : AbsoluteValue K ℝ} {k t : ℝ}

section
variable [Price.Geometry] {A D X : Type} [Fintype D] [Finite X]

lemma approximate_between {W : Finset A → ℝ} (p : Price W v)
    (L : Layout D X) (T : X → K) (x y z : D → A) (ht : t ∈ Icc 0 1) :
    p.real (L.map z) T ≤ (1-t) * p.real (L.map x) T + t * p.real (L.map y) T +
      ∑ i, defect p.d t (x i) (y i) (z i) * log (Nat.card (L.Leg i)) := by
  classical
  let : DecidableEq (A ⊕ D) := Classical.typeDecidableEq _
  obtain ⟨_,q,hq,hb⟩ := Price.Geometry.insert_many p x y _ (fun _ => ht)
  have e (f : D → A) :
      p.real (L.map f) T = q.real (L.map (Sum.inl ∘ f)) T := by
    rw [Layout.map_comp]
    exact congrArg (WithBot.unbotD 0) (hq _ T).symm
  rw [e x,e y,e z]
  have hc := q.real_between L T (Sum.inl ∘ x) (Sum.inl ∘ y) Sum.inr ht (fun i _ => hb i)
  refine (sub_le_iff_le_add'.mp ((le_abs_self _).trans
    (q.move_on L T (Sum.inl ∘ z) Sum.inr Finset.univ (by simp)))).trans
    (add_le_add hc (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)))
  change q.d _ _ ≤ _
  rw [q.d_comm]
  refine Real.le_sqrt_of_sq_le ?_
  simpa only [Function.comp_apply,hq.d] using Price.Geometry.cat q ht (hb i) (.inl (z i))


lemma q_between (p : QPrice A v true k) (hv : IsNonarchimedean v) (hk : 0 ≤ k)
    (L : Layout D X) (T : X → K) (x y z : D → A) (ht : t ∈ Icc 0 1) :
    p.real (L.map z) T ≤ (1-t) * p.real (L.map x) T + t * p.real (L.map y) T +
      ∑ i, defect p.dist t (x i) (y i) (z i) * log (Nat.card (L.Leg i)) := by
  obtain ⟨_,h,e⟩ := QPrice.exists_target hv hk
  exact approximate_between (p.toPrice h e) L T x y z ht

end

lemma affine_defect {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (x y : A) (r : ℝ) :
    defect dist r x y ((1-r) • x + r • y) = 0 := by
  simp only [defect,dist_eq_norm]
  rw [show x - ((1-r) • x + r • y) = r • (x-y) by module,
    show y - ((1-r) • x + r • y) = (r-1) • (x-y) by module]
  simp only [norm_smul, Real.norm_eq_abs,mul_pow,sq_abs]
  apply (congrArg Real.sqrt ?_).trans Real.sqrt_zero
  ring

variable {b : Bool}

lemma Rep.small_defect (p : Rep S v b k) {x y z} (h : Scene.Mix t x y z) :
    Tendsto (fun i => defect i.price.dist t x y z) p.f (𝓝 0) := by
  cases h with
  | apt a u w =>
    have sq r s := (p.good.step (.apt a r s)).pow 2
    rw [← affine_defect u w t]
    exact ((((sq ..).const_mul _).add ((sq ..).const_mul _)).sub ((sq ..).const_mul _)).sqrt


lemma Rep.exact_defect (p : Rep S v true k) (x y z : ℝ) (hz : z = (1-t) • x + t • y) :
    ∀ᶠ i in p.f, defect i.price.dist t (S.core x) (S.core y) (S.core z) = 0 := by
  let R := |x|+|y|+|z|
  filter_upwards [p.good.core rfl R] with i hi
  have hx : x ∈ Icc (-R) R := by constructor <;> (first
                                                  | (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                     have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                     have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps))
                                                     have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|y|)) q3 q4
                                                     have q6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q5 (And.left (@Cash.Rules.abs_rule ℝ q2 y))
                                                     have q7 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |z| 1 Cash.Proof.eps))
                                                     have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|z|)) q3 q7
                                                     have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 (And.left (@Cash.Rules.abs_rule ℝ q2 z))
                                                     have q10 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |x| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps))
                                                     have q11 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|x|)) (@Cash.Proof.normAtom ℝ q2 (|y|)) q10
                                                     have q12 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |x| 1 Cash.Proof.eps)))
                                                       (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |z| 1 Cash.Proof.eps))
                                                     have q13 := Cash.Proof.normAdd _ _ _ _ _ q11 (@Cash.Proof.normAtom ℝ q2 (|z|)) q12
                                                     have q14 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |y| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q15 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |x| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q16 := Cash.Proof.both _ _ _ _ _ _ _ q14 q15 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                     have q17 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |z| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q18 := Cash.Proof.both _ _ _ _ _ _ _ q16 q17 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                     have q19 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 x) q19
                                                     have q21 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q13 q18) q20 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                     have q24 := And.right (And.right (@Cash.Rules.abs_rule ℝ q2 x))
                                                     have q25 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     have q26 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |x| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
                                                     have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|x|)) (Cash.Proof.normNeg _ _ _ q20 q25) q26
                                                     have q28 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 (And.left q24)
                                                     have q31 := fun (q1 : ¬-R ≤ x) => have q22 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q21 (Cash.Proof.negLE _ _ _ q1) :); have q23 := (Cash.Proof.hadd _ _ _ _ _ q9 q22
                                                       (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q17 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                       have q29 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q23 q28 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                       (@Cash.Proof.azr ℝ _ _)) q25 (@Cash.Proof.azr ℝ _ _)) :); have q30 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q6 q29 q14 :); (Cash.Proof.hfalse q30 :)
                                                     exact Classical.byContradiction q31)
                                                  | (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                     have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                     have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |z| 1 Cash.Proof.eps))
                                                     have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|z|)) q3 q4
                                                     have q6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q5 (And.left (@Cash.Rules.abs_rule ℝ q2 z))
                                                     have q7 := And.left (And.right (@Cash.Rules.abs_rule ℝ q2 x))
                                                     have q8 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 x) q8
                                                     have q10 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |x| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
                                                     have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|x|)) q9 q10
                                                     have q12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 q7
                                                     have q13 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |x| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps))
                                                     have q14 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|x|)) (@Cash.Proof.normAtom ℝ q2 (|y|)) q13
                                                     have q15 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |z| 1 Cash.Proof.eps))
                                                     have q16 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |z| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps)))
                                                       (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |x| 1 Cash.Proof.eps))
                                                     have q17 := Cash.Proof.normAdd _ _ _ _ _ q14 (@Cash.Proof.normAtom ℝ q2 (|z|)) (Cash.Proof.left0 _ _ _ _ _ q15 q16)
                                                     have q18 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |z| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q19 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |y| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q20 := Cash.Proof.both _ _ _ _ _ _ _ q18 q19 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                     have q21 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |x| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q22 := Cash.Proof.both _ _ _ _ _ _ _ q20 q21 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                     have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 x) (Cash.Proof.normNeg _ _ _ q17 q22) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
                                                       (@Cash.Proof.aj ℝ _ _ _))
                                                     have q26 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps))
                                                     have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|y|)) q3 q26
                                                     have q28 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 (And.left (@Cash.Rules.abs_rule ℝ q2 y))
                                                     have q29 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |y| 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     have q30 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |z| 1 Cash.Proof.eps))
                                                     have q33 := fun (q1 : ¬x ≤ R) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q23 (Cash.Proof.negLE _ _ _ q1) :); have q25 := (Cash.Proof.hadd _ _ _ _ _ q12 q24
                                                       (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q21 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) :);
                                                       have q31 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q25 q28 (Cash.Proof.left1 _ _ _ _ _ q29 q30) :); have q32 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q6 q31 q18 :);
                                                       (Cash.Proof.hfalse q32 :)
                                                     exact Classical.byContradiction q33))
  have hy : y ∈ Icc (-R) R := by constructor <;> (first
                                                  | (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                     have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                     have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |z| 1 Cash.Proof.eps))
                                                     have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|z|)) q3 q4
                                                     have q6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q5 (And.left (@Cash.Rules.abs_rule ℝ q2 z))
                                                     have q7 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |x| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps))
                                                     have q8 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|x|)) (@Cash.Proof.normAtom ℝ q2 (|y|)) q7
                                                     have q9 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |x| 1 Cash.Proof.eps)))
                                                       (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |z| 1 Cash.Proof.eps))
                                                     have q10 := Cash.Proof.normAdd _ _ _ _ _ q8 (@Cash.Proof.normAtom ℝ q2 (|z|)) q9
                                                     have q11 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |y| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q12 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |x| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q13 := Cash.Proof.both _ _ _ _ _ _ _ q11 q12 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                     have q14 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |z| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q15 := Cash.Proof.both _ _ _ _ _ _ _ q13 q14 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                     have q16 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 y) q16
                                                     have q18 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q10 q15) q17 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                     have q20 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |x| 1 Cash.Proof.eps))
                                                     have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|x|)) q3 q20
                                                     have q22 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q21 (And.left (@Cash.Rules.abs_rule ℝ q2 x))
                                                     have q23 := And.right (And.right (@Cash.Rules.abs_rule ℝ q2 y))
                                                     have q24 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     have q25 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
                                                     have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|y|)) (Cash.Proof.normNeg _ _ _ q17 q24) q25
                                                     have q27 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q26 (And.left q23)
                                                     have q28 := Cash.Proof.hadd _ _ _ _ _ q22 q27 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q7 (@Cash.Proof.aj ℝ _ _ _))
                                                     have q31 := fun (q1 : ¬-R ≤ y) => have q19 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 (Cash.Proof.negLE _ _ _ q1) :);
                                                       have q29 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q19 q28 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                       (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q24 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) :);
                                                       have q30 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q6 q29 q14 :); (Cash.Proof.hfalse q30 :)
                                                     exact Classical.byContradiction q31)
                                                  | (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                     have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                     have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |z| 1 Cash.Proof.eps))
                                                     have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|z|)) q3 q4
                                                     have q6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q5 (And.left (@Cash.Rules.abs_rule ℝ q2 z))
                                                     have q7 := And.left (And.right (@Cash.Rules.abs_rule ℝ q2 y))
                                                     have q8 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 y) q8
                                                     have q10 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
                                                     have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|y|)) q9 q10
                                                     have q12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 q7
                                                     have q13 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |x| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps))
                                                     have q14 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|x|)) (@Cash.Proof.normAtom ℝ q2 (|y|)) q13
                                                     have q15 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |z| 1 Cash.Proof.eps))
                                                     have q16 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |z| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps)))
                                                       (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |x| 1 Cash.Proof.eps))
                                                     have q17 := Cash.Proof.normAdd _ _ _ _ _ q14 (@Cash.Proof.normAtom ℝ q2 (|z|)) (Cash.Proof.left0 _ _ _ _ _ q15 q16)
                                                     have q18 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |z| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q19 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |y| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q20 := Cash.Proof.both _ _ _ _ _ _ _ q18 q19 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                     have q21 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |x| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q22 := Cash.Proof.both _ _ _ _ _ _ _ q20 q21 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                     have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 y) (Cash.Proof.normNeg _ _ _ q17 q22) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
                                                       (@Cash.Proof.aj ℝ _ _ _))
                                                     have q26 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |x| 1 Cash.Proof.eps))
                                                     have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|x|)) q3 q26
                                                     have q28 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 (And.left (@Cash.Rules.abs_rule ℝ q2 x))
                                                     have q29 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |x| 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     have q30 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |z| 1 Cash.Proof.eps))
                                                     have q33 := fun (q1 : ¬y ≤ R) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q23 (Cash.Proof.negLE _ _ _ q1) :); have q25 := (Cash.Proof.hadd _ _ _ _ _ q12 q24
                                                       (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q19 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                       (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q31 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q25 q28 (Cash.Proof.left1 _ _ _ _ _ q29 q30) :);
                                                       have q32 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q6 q31 q18 :); (Cash.Proof.hfalse q32 :)
                                                     exact Classical.byContradiction q33))
  have hz' : z ∈ Icc (-R) R := by constructor <;> (first
                                                   | (set_option backward.isDefEq.respectTransparency false in
                                                      let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                      have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                      have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps))
                                                      have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|y|)) q3 q4
                                                      have q6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q5 (And.left (@Cash.Rules.abs_rule ℝ q2 y))
                                                      have q7 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre z 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 z) q7
                                                      have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre z 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q10 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |z| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre z 1 Cash.Proof.eps))
                                                      have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|z|)) (Cash.Proof.normNeg _ _ _ q8 q9) q10
                                                      have q12 := And.right (And.right (@Cash.Rules.abs_rule ℝ q2 z))
                                                      have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 (And.left q12)
                                                      have q14 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |x| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps))
                                                      have q15 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|x|)) (@Cash.Proof.normAtom ℝ q2 (|y|)) q14
                                                      have q16 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |x| 1 Cash.Proof.eps)))
                                                        (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |z| 1 Cash.Proof.eps))
                                                      have q17 := Cash.Proof.normAdd _ _ _ _ _ q15 (@Cash.Proof.normAtom ℝ q2 (|z|)) q16
                                                      have q18 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |y| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q19 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |x| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q20 := Cash.Proof.both _ _ _ _ _ _ _ q18 q19 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                      have q21 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |z| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q22 := Cash.Proof.both _ _ _ _ _ _ _ q20 q21 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                      have q23 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q17 q22) q8 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                      have q26 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |x| 1 Cash.Proof.eps))
                                                      have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|x|)) q3 q26
                                                      have q28 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 (And.left (@Cash.Rules.abs_rule ℝ q2 x))
                                                      have q29 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |x| 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q30 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps))
                                                      have q33 := fun (q1 : ¬-R ≤ z) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q23 (Cash.Proof.negLE _ _ _ q1) :); have q25 := (Cash.Proof.hadd _ _ _ _ _ q13 q24
                                                        (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q7 q21 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) :);
                                                        have q31 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q25 q28 (Cash.Proof.left1 _ _ _ _ _ q29 q30) :); have q32 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q6 q31 q18 :);
                                                        (Cash.Proof.hfalse q32 :)
                                                      exact Classical.byContradiction q33)
                                                   | (set_option backward.isDefEq.respectTransparency false in
                                                      let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                      have q3 := And.left (And.right (@Cash.Rules.abs_rule ℝ q2 z))
                                                      have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre z 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 z) q4
                                                      have q6 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |z| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre z 1 Cash.Proof.eps))
                                                      have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|z|)) q5 q6
                                                      have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 q3
                                                      have q9 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |x| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps))
                                                      have q10 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|x|)) (@Cash.Proof.normAtom ℝ q2 (|y|)) q9
                                                      have q11 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |z| 1 Cash.Proof.eps))
                                                      have q12 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |z| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps)))
                                                        (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |x| 1 Cash.Proof.eps))
                                                      have q13 := Cash.Proof.normAdd _ _ _ _ _ q10 (@Cash.Proof.normAtom ℝ q2 (|z|)) (Cash.Proof.left0 _ _ _ _ _ q11 q12)
                                                      have q14 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |z| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q15 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |y| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q16 := Cash.Proof.both _ _ _ _ _ _ _ q14 q15 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                      have q17 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |x| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q18 := Cash.Proof.both _ _ _ _ _ _ _ q16 q17 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                      have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 z) (Cash.Proof.normNeg _ _ _ q13 q18) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
                                                        (@Cash.Proof.aj ℝ _ _ _))
                                                      have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                      have q22 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps))
                                                      have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|y|)) q21 q22
                                                      have q24 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 (And.left (@Cash.Rules.abs_rule ℝ q2 y))
                                                      have q25 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |x| 1 Cash.Proof.eps))
                                                      have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|x|)) q21 q25
                                                      have q27 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q26 (And.left (@Cash.Rules.abs_rule ℝ q2 x))
                                                      have q28 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |x| 1 Cash.Proof.eps))
                                                      have q30 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre z 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q31 := Cash.Proof.both _ _ _ _ _ _ _ q14 q30 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                      have q33 := fun (q1 : ¬z ≤ R) => have q20 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q19 (Cash.Proof.negLE _ _ _ q1) :); have q29 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q20
                                                        (Cash.Proof.hadd _ _ _ _ _ q24 q27 q28) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _))
                                                        (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                        have q32 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q29 q31 :); (Cash.Proof.hfalse q32 :)
                                                      exact Classical.byContradiction q33))
  rw [defect,hi _ hx _ hz',hi _ hy _ hz',hi _ hx _ hy,hz]
  exact affine_defect x y t

variable (C : Card S K) (σ : Arch K) (p : Cold S)

lemma ray_term (j : C.D) (ht : 0 < t) :
    Tendsto (fun i => defect i.price.dist t 0 (C.site j) (t • C.site j) *
      log (Nat.card ((C.round i.t).lay.Leg j))) p.f (𝓝 0) := by
  by_cases h : C.site j ∈ range S.core
  · obtain ⟨r,hr⟩ := h
    apply tendsto_const_nhds.congr'
    filter_upwards [p.exact_defect 0 r (t*r) (t:=t) (by simp)] with i hi
    rw [Scene.core_zero] at hi
    rw [← hr,Scene.smul_core ht.le,hi,zero_mul]
  obtain ⟨b,hb⟩ := C.leg j h
  have hm : Scene.Mix t 0 (C.site j) (t • C.site j) := by
    obtain ⟨a,x,e⟩ := Scene.exists_site (C.site j)
    rw [← e, ← a.site_smul ht.le]
    simpa using Scene.Mix.apt (t:=t) a 0 x

  have l := (p.small_defect hm).mul_const b
  rw [zero_mul] at l
  refine squeeze_zero' (.of_forall fun i =>
    mul_nonneg (Real.sqrt_nonneg _) (Real.log_natCast_nonneg _))
    ((p.good.temp.eventually hb).mono fun i hi =>
      mul_le_mul_of_nonneg_left hi (Real.sqrt_nonneg _)) l


private lemma unbot_nonpos {x : WithBot ℝ} (h : x ≤ 0) : x.unbotD 0 ≤ 0 := by
  cases x with
  | bot => exact le_rfl
  | coe => exact WithBot.coe_le_coe.mp h

lemma origin_le {D X : Type} [Finite X]
    (i : State S (trivAV ℂ) true 0) (L : Layout D X) (T : X → ℂ) :
    i.price.real (L.map fun _ => 0) T ≤ 0 := by
  let := Fintype.ofFinite X
  rw [Layout.map_const]
  apply unbot_nonpos
  rw [QPrice.val_atom,QPrice.width_singleton_na,soft_zero]
  apply Finset.sup_le
  intro x _
  cases logBot _ <;> simp [scaleBot]

variable [Price.Geometry]

lemma ray_card (ht : 0 < t) (ht' : t ≤ 1) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in p.f, (C.scale t ht).play σ i ≤ C.play σ i + δ := by
  let := Fintype.ofFinite C.D
  have l := (tendsto_finsetSum Finset.univ (fun j _ => ray_term C p j ht)).const_mul (C.rate/t)
  rw [Finset.sum_const_zero,mul_zero] at l
  filter_upwards [l.eventually (ge_mem_nhds hd)] with i hi
  have h := q_between i.price (trivAV_ultra _) (by (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                    have q3 := Eq.trans (@Cash.Rules.div_rule ℝ q2 0 (Nat.cast i.t)) (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.mzl ℝ _ _))
                                                    have q4 := Cash.Proof.normNeg _ _ _ q3 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                    have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q4 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                    have q8 := fun (q1 : @Not (@LE.le ℝ _ 0 (0 / Nat.cast i.t))) => have q6 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q5 (Cash.Proof.negLE _ _ _ q1) :);
                                                      have q7 := (Cash.Proof.hadd _ _ _ _ _ q6 (@Cash.Proof.hz ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z) :); (Cash.Proof.hfalse q7 :)
                                                    exact Classical.byContradiction q8)) (C.round i.t).lay
    (σ ∘ (C.round i.t).tensor) (fun _ => 0) C.site (fun j => t • C.site j) ⟨ht.le,ht'⟩
  simp only [Card.play,Card.scale,Round.cost]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   let q2 := C.score i.t
   let q3 := C.round i.t
   have q4 := @Round.finite ((Card.scale t ht C).D) K qi1 ((Card.scale t ht C).round i.t)
   let q5 := q3.lay
   let q6 := DFunLike.coe σ ∘ q3.tensor
   let q7 := QPrice.real i.price (Layout.map q5 fun d => t • C.site d) q6
   have q8 := @Round.finite C.D K qi1 q3
   let q9 := QPrice.real i.price (Layout.map q5 C.site) q6
   let q10 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q11 := Cash.Proof.pre t 1 Cash.Proof.eps
   have q12 := @Cash.Proof.cLeaf ℝ q10 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 t) q12
   let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
   have q15 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q14
   have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q10) q13 q15
   have q17 := @Cash.Proof.certify _ q10 Cash.Proof.Kind.ge _ _ _ q16 ht'
   let q18 := DFunLike.coe σ ∘ q3.tensor
   let q19 := QPrice.real i.price (Layout.map q5 fun x => 0) q18
   let q20 := Cash.Proof.pre q19 1 Cash.Proof.eps
   have q21 := @Cash.Proof.cLeaf ℝ q10 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 q19) q21
   let q23 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
   have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q10) q22 (@Cash.Proof.azl ℝ q10 q23)
   have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 (@origin_le S C.D _ q8 i q5 q18)
   have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q10 q20) (@Eq.refl Bool true)
   have q27 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q20)
   have q28 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q27 rfl
   let q29 := Cash.Proof.pre t 1 q20
   have q30 := @Cash.Proof.ajs ℝ q10 q23 (Cash.Proof.leaf ⟨1, 0, 0⟩ q29)
   have q31 := Cash.Proof.hmul _ _ _ _ _ q17 q25 (Cash.Proof.mulL _ _ _ _ _ _ q26 q28 q30)
   have q32 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q10) (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q33 := @Cash.Proof.azr ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C.rate 1 Cash.Proof.eps))
   have q34 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 C.rate) q32 q33
   have q35 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q34 (@Card.pos S K qi1 C)
   have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q10) (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   let q38 := Cash.Proof.pre t⁻¹ 1 Cash.Proof.eps
   have q39 := @Cash.Proof.azr ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q38)
   have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 (t⁻¹)) q37 q39
   have q42 := fun (q36 : 0 < t⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q40 q36
   have q44 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q10) q13 (@Cash.Proof.azl ℝ q10 q14)
   have q46 := fun (q43 : t ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q44 q43
   have q47 := And.right (And.right (@Cash.Rules.inv_rule ℝ q10 t))
   have q49 := @Cash.Proof.azr ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11)
   have q50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 t) q32 q49
   have q51 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q50 ht
   have q52 := @Cash.Proof.cLeaf ℝ q10 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q54 := fun (q48 : Cash.Proof.Holds Cash.Proof.Kind.ge q14) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q48 q51 q52)
   have q55 := Or.resolve_right (Or.imp q42 q46 (And.left q47)) q54
   have q56 := Cash.Proof.preL C.rate _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q38)
   have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
   have q58 := @Cash.Proof.preR ℝ _ (t⁻¹) q20 Cash.Proof.eps q20 1 (@Cash.Proof.epsR ℝ q10 q20)
   let q59 := Cash.Proof.pre t⁻¹ 1 q20
   have q60 := Cash.Proof.preR C.rate _ _ _ 1 (@Cash.Proof.preL ℝ _ t q20 q38 q59 1 q58)
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR C.rate _ _ _ 1 q58) (@Eq.refl Bool true)
   let q63 := Cash.Proof.pre t 1 q59
   let q64 := Cash.Proof.pre C.rate 1 q63
   let q65 := Cash.Proof.pre C.rate 1 q59
   have q66 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q64) (Cash.Proof.leaf ⟨0, 1, 0⟩ q65)
   have q67 := Cash.Proof.hmul Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q31 (Cash.Proof.hmul _ _ _ _ _ q35 q55 q57) (Cash.Proof.mulL _ _ _ _ _ _ q61 q62 q66)
   have q68 := Cash.Proof.preR q9 _ _ _ 1 (@Cash.Proof.epsR ℝ q10 q11)
   have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q68 (@Eq.refl Bool true)
   have q70 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 t) (@Cash.Proof.normAtom ℝ q10 q9) q69
   have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 q20) rfl
   have q72 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q27 rfl
   let q73 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
   let q74 := Cash.Proof.leaf ⟨0, 1, 0⟩ q29
   have q75 := Cash.Proof.mulL _ _ _ _ _ _ q71 q72 (@Cash.Proof.ajs ℝ q10 q73 q74)
   have q76 := Cash.Proof.normMul _ _ _ _ _ q16 (@Cash.Proof.normAtom ℝ q10 q19) q75
   let q77 := Cash.Proof.pre q9 1 q11
   let q78 := Cash.Proof.leaf ⟨1, 0, 0⟩ q77
   have q79 := @Cash.Proof.aj ℝ q10 q74 (Cash.Proof.node q73 q78)
   have q80 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q73 q78) q79
   let q81 := ∑ i_1, defect (QPrice.dist i.price) t 0 (C.site i_1) (t • C.site i_1) * log (Nat.cast (Nat.card (Layout.Leg q5 i_1)))
   let q82 := Cash.Proof.pre q81 1 Cash.Proof.eps
   let q83 := Cash.Proof.leaf ⟨1, 0, 0⟩ q82
   let q84 := Cash.Proof.node q73 q83
   have q85 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q73 q83) (@Cash.Proof.aj ℝ q10 q84 q78)
   have q86 := @Cash.Proof.aj ℝ q10 q74 (Cash.Proof.node q84 q78)
   have q87 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q76 q70 q80) (@Cash.Proof.normAtom ℝ q10 q81) (Cash.Proof.left1 _ _ _ _ _ q85 q86)
   let q88 := Cash.Proof.pre q7 1 Cash.Proof.eps
   have q89 := @Cash.Proof.cLeaf ℝ q10 q88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q90 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 q7) q89
   let q91 := Cash.Proof.leaf ⟨0, 1, 0⟩ q88
   let q92 := Cash.Proof.node q78 q91
   have q93 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q78 q91) (@Cash.Proof.aj ℝ q10 q84 q92)
   have q94 := @Cash.Proof.aj ℝ q10 q74 (Cash.Proof.node q84 q92)
   have q95 := Cash.Proof.normSub _ _ _ _ _ q87 q90 (Cash.Proof.left1 _ _ _ _ _ q93 q94)
   have q96 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q95 h
   have q97 := Cash.Proof.preL (t⁻¹) _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q20)
   have q98 := @Cash.Proof.preL ℝ _ C.rate q38 q29 q63 1 (@Cash.Proof.preR ℝ _ t q38 q20 q59 1 q97)
   have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q98 (@Eq.refl Bool true)
   have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL C.rate _ _ _ 1 q97) (@Eq.refl Bool true)
   have q101 := @Cash.Proof.preL ℝ _ (t⁻¹) Cash.Proof.eps q82 q82 1 (@Cash.Proof.epsL ℝ q10 q82)
   let q102 := Cash.Proof.pre t⁻¹ 1 q82
   have q103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ C.rate q38 q82 q102 1 q101) (@Eq.refl Bool true)
   let q104 := Cash.Proof.leaf ⟨1, 0, 0⟩ q65
   let q105 := Cash.Proof.pre C.rate 1 q102
   let q106 := Cash.Proof.leaf ⟨1, 0, 0⟩ q105
   have q107 := Cash.Proof.mulR _ _ _ _ _ _ q100 q103 (@Cash.Proof.ajs ℝ q10 q104 q106)
   have q108 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR ℝ q10 q38)
   let q109 := Cash.Proof.pre t 1 q38
   let q110 := Cash.Proof.pre q9 1 q109
   have q111 := @Cash.Proof.preL ℝ _ C.rate q38 q77 q110 1 (Cash.Proof.preR q9 _ _ _ 1 q108)
   have q112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q111 rfl
   have q113 := @Cash.Proof.preL ℝ _ (t⁻¹) Cash.Proof.eps q88 q88 1 (@Cash.Proof.epsL ℝ q10 q88)
   let q114 := Cash.Proof.pre t⁻¹ 1 q88
   have q115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ C.rate q38 q88 q114 1 q113) (@Eq.refl Bool true)
   have q116 := Cash.Proof.mulR _ _ _ _ _ _ q112 q115 (@Cash.Proof.aj ℝ _ _ _)
   have q117 := Cash.Proof.mulR _ _ _ _ _ _ q107 q116 (@Cash.Proof.aj ℝ _ _ _)
   have q118 := Cash.Proof.mulR _ _ _ _ _ _ q99 q117 (@Cash.Proof.aj ℝ _ _ _)
   have q119 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q35 q55 q57) q96 q118
   have q120 := @Cash.Proof.cLeaf ℝ q10 q105 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q121 := Cash.Proof.normMul _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.div_rule ℝ _ _ t) (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 C.rate) (@Cash.Proof.normAtom ℝ q10 (t⁻¹)) q57))
     (@Cash.Proof.normAtom ℝ q10 q81) q103
   have q122 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 δ) (Cash.Proof.normNeg _ _ _ q121 q120) (@Cash.Proof.ajs ℝ _ _ _)
   have q123 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q122 hi
   have q126 := fun (q124 : t = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q44 q124
   have q128 := @Cash.Proof.cLeaf ℝ q10 q109 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q129 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q38)
   have q130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q129 rfl
   have q131 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 t) (@Cash.Proof.normAtom ℝ q10 (t⁻¹)) q130
   have q132 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q10) (Cash.Proof.normNeg _ _ _ q131 q128) (@Cash.Proof.aj ℝ _ _ _)
   have q134 := fun (q127 : t * t⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q132 q127
   have q137 := fun (q135 : Cash.Proof.Holds Cash.Proof.Kind.eq q14) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q135 q51 q52)
   have q138 := Or.resolve_left (Or.imp q126 q134 (And.right (And.right q47))) q137
   have q139 := Cash.Proof.preR q9 _ _ _ 1 (@Cash.Proof.epsR ℝ q10 q109)
   let q140 := Cash.Proof.pre q9 1 Cash.Proof.eps
   have q141 := @Cash.Proof.preR ℝ _ C.rate q109 q140 q110 1 q139
   have q142 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q141 (@Eq.refl Bool true)
   let q143 := Cash.Proof.pre C.rate 1 q140
   have q144 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 q143) (@Eq.refl Bool true)
   let q145 := Cash.Proof.leaf ⟨1, 0, 0⟩ q143
   let q146 := Cash.Proof.pre C.rate 1 q110
   let q147 := Cash.Proof.leaf ⟨0, 1, 0⟩ q146
   have q148 := Cash.Proof.mulL _ _ _ _ _ _ q144 q142 (@Cash.Proof.aj ℝ q10 q145 q147)
   have q149 := Cash.Proof.hadd _ _ _ _ _ q123 (Cash.Proof.heqMul _ _ _ q138 q148) (@Cash.Proof.right1 ℝ _ q145 q147 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q147 _ _ (@Cash.Proof.ajs ℝ _ _ q147) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ q145 _))
   have q150 := Eq.trans (@Cash.Rules.div_rule ℝ q10 C.rate t) (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 C.rate) (@Cash.Proof.normAtom ℝ q10 (t⁻¹)) q57)
   have q151 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ C.rate q38 q88 q114 1 q113) rfl
   have q152 := Cash.Proof.normMul _ _ _ _ _ q150 (@Cash.Proof.normAtom ℝ q10 q7) q151
   let q153 := Cash.Proof.pre C.rate 1 q114
   let q154 := Cash.Proof.leaf ⟨1, 0, 0⟩ q153
   have q155 := @Cash.Proof.ajs ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) q154
   have q156 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q2) q152 q155
   have q157 := @Cash.Proof.preL ℝ _ C.rate Cash.Proof.eps q140 q140 1 (@Cash.Proof.epsL ℝ q10 q140)
   have q158 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q157 (@Eq.refl Bool true)
   have q159 := @Cash.Proof.normMul ℝ _ C.rate q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C.rate 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q140) q145 (@Cash.Proof.normAtom ℝ q10 C.rate) (@Cash.Proof.normAtom ℝ q10 q9) q158
   have q160 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q2) q159 (@Cash.Proof.ajs ℝ _ _ q145)
   have q161 := Cash.Proof.normAdd _ _ _ _ _ q160 (@Cash.Proof.normAtom ℝ q10 δ) (@Cash.Proof.left1 ℝ _ q145 _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ q145 _))
   have q162 := @Cash.Proof.cLeaf ℝ q10 q143 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q163 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q164 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre δ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q165 := Cash.Proof.both _ _ _ _ _ _ _ q163 q164 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q166 := Cash.Proof.both _ _ _ _ _ _ _ q162 q165 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   let q167 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre δ 1 Cash.Proof.eps)
   have q168 := Cash.Proof.right0 _ _ _ _ _ q163 (@Cash.Proof.azl ℝ q10 q167)
   have q169 := Cash.Proof.left1 _ _ _ _ _ q168 (@Cash.Proof.aj ℝ q10 q154 q167)
   have q170 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q143) (Cash.Proof.node q154 q167)
   have q171 := Cash.Proof.normSub _ _ _ _ _ q156 (Cash.Proof.normNeg _ _ _ q161 q166) (Cash.Proof.right1 _ _ _ _ _ q169 q170)
   let q173 := Cash.Proof.node q147 q154
   have q174 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q147 q154) q164 (@Cash.Proof.azr ℝ q10 q173)
   let q175 := Cash.Proof.leaf ⟨0, 1, 0⟩ q105
   have q176 := Cash.Proof.left1 _ _ _ _ _ q174 (@Cash.Proof.aj ℝ q10 q175 q173)
   have q177 := @Cash.Proof.azl ℝ q10 (Cash.Proof.node q175 q173)
   have q179 := @Cash.Proof.left0 ℝ _ q106 q104 q175 Cash.Proof.z q104 q120 (@Cash.Proof.azl ℝ q10 q104)
   have q180 := @Cash.Proof.cLeaf ℝ q10 q146 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q181 := @Cash.Proof.cLeaf ℝ q10 q153 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q182 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q146) (Cash.Proof.leaf ⟨0, 1, 0⟩ q153) q147 q154 Cash.Proof.z Cash.Proof.z Cash.Proof.z q180 q181 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q183 := Cash.Proof.both _ _ _ _ _ _ _ q179 q182 (@Cash.Proof.azr ℝ q10 q104)
   have q184 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q64) q104
   have q187 := fun (q1 : ¬q2 + C.rate / t * q7 ≤ q2 + C.rate * q9 + δ) => have q172 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q171 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q178 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q149 q172
     (Cash.Proof.both _ _ _ _ _ _ _ q162 q176 q177) :); have q185 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q119 q178 (Cash.Proof.left1 _ _ _ _ _ q183 q184) :);
     have q186 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q67 q185 (@Cash.Proof.both ℝ _ _ _ _ q104 _ _ _ (@Cash.Proof.cLeaf ℝ _ q64 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q65 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azl ℝ q10 Cash.Proof.z)) :); (Cash.Proof.hfalse q186 :)
   exact Classical.byContradiction q187)



lemma ray_menu (m : Menu S K) (ht : 0 < t) (ht' : t ≤ 1) :
    (m.scale t ht).eval σ p ≤ m.eval σ p := by
  refine le_of_forall_pos_le_add fun δ hd => le_of_tendsto_of_tendsto
    ((m.scale t ht).tendsto σ p (.cold σ)) ((m.tendsto σ p (.cold σ)).add_const δ) ?_
  filter_upwards [eventually_all.mpr fun a => ray_card (m.card a) σ p ht ht' hd] with i hi
  exact (m.scale t ht).play_le σ i ((m.floor_le σ i).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                rename_i qi1 _
                                                                let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre δ 1 Cash.Proof.eps))
                                                                have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 δ) q3 q4
                                                                have q6 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q5 hd
                                                                have q7 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Menu.play m σ i)) (@Cash.Proof.normAtom ℝ q2 δ) (@Cash.Proof.ajs ℝ _ _ _)
                                                                have q8 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre δ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Menu.play m σ i) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q10 := Cash.Proof.both _ _ _ _ _ _ _ q8 q9 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                have q11 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre δ 1 Cash.Proof.eps))
                                                                have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Menu.play m σ i)) (Cash.Proof.normNeg _ _ _ q7 q10) (Cash.Proof.right1 _ _ _ _ _ q9 q11)
                                                                have q15 := fun (q1 : ¬Menu.play m σ i ≤ Menu.play m σ i + δ) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :);
                                                                  (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q6 q13 q8) :)
                                                                exact Classical.byContradiction q15)))
    fun a => (hi a).trans (add_le_add (m.card_le σ i a) le_rfl)

lemma ray_mono [NumberField K] (x : Bag S K) {r s : Factor} (h : r ≤ s)
    (q : (cold K).Rep S 0) :
    (cold K).profile q (x.scale r) ≤ (cold K).profile q (x.scale s) := by
  let a : Factor := ⟨r.val/s.val, Set.mem_Ioi.mpr (div_pos r.pos s.pos)⟩
  have ha : a.val ≤ 1 := (div_le_one s.pos).mpr h
  rw [show r = a.prod s from Subtype.ext (div_mul_cancel₀ _ s.pos.ne').symm,Bag.scale_prod]
  generalize x.scale s = y
  induction y using Multiset.induction_on with
  | empty => exact le_rfl
  | cons m y ih =>
    rw [← Multiset.singleton_add,Bag.scale_add,map_add,map_add]
    apply add_le_add _ ih
    simp only [Bag.scale,Multiset.map_singleton,Air.profile_one]
    exact ray_menu (arch0 K) q m a.pos ha

end OAI.NumberTheory.RankCircuits.PF
