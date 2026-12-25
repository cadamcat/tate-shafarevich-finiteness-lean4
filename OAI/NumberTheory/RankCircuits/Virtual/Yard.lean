-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Virtual.Completion

/-!
# Filtration to a seminormed algebra
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

/-- Height bounds (higher = stronger), on a possibly partial domain. -/
structure Yard (L : Type) [NormedField L] (A : Type*) [CommRing A] [Algebra L A] where
  High : A → ℝ → Prop
  scalar (r : L) (a : ℝ) (h : ‖r‖ ≤ exp (-a)) : High (algebraMap L A r) a
  weaken {z a b} : High z a → b ≤ a → High z b
  sub {z w a} : High z a → High w a → High (z-w) a
  mul {z w a b} : High z a → High w b → High (z*w) (a+b)
  root {z a b} (n : ℕ) : 0 < n → High z b → High (z^n) (n*a) → High z a

namespace Yard
variable {A : Type*} [CommRing A] [Algebra L A]
  (Y : Yard L A) {z w : A} {a b : ℝ}

lemma high_zero (a) : Y.High 0 a := by simpa using Y.scalar 0 a (by rw [norm_zero]; positivity)

lemma neg (h : Y.High z a) : Y.High (-z) a := by simpa using Y.sub (Y.high_zero a) h

lemma add (h : Y.High z a) (g : Y.High w a) : Y.High (z+w) a := by
  simpa using Y.sub h (Y.neg g)

lemma high_one : Y.High 1 0 := by simpa using Y.scalar 1 0 (by simp)

end Yard

lemma exp_surj {r : ℝ} (hr : 0 < r) : ∃ a, r = exp (-a) :=
  ⟨-Real.log r, by rw [neg_neg, Real.exp_log hr]⟩

lemma exp_close {r : ℝ} (hr : 0 ≤ r) {P : ℝ → Prop}
    (hc : IsClosed {t | P t}) (h : ∀ a, r < exp (-a) → P (exp (-a))) : P r :=
  hc.closure_subset <| closure_mono (show Ioi r ⊆ {t | P t} from by
    intro t ht
    obtain ⟨a,rfl⟩ := exp_surj (hr.trans_lt ht)
    exact h a ht) (by simp)

lemma exp_test {r t : ℝ} (hr : 0 ≤ r) (h : ∀ a, r < exp (-a) → t ≤ exp (-a)) : t ≤ r :=
  exp_close hr isClosed_Ici h

lemma exp_bound (r : ℝ) : ∃ a, r ≤ exp (-a) := by
  obtain ⟨a,h⟩ := exp_surj (show 0 < max 1 r by (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                 have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (max 1 r) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (max 1 r)) q3
                                                 have q5 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (max 1 r) 1 Cash.Proof.eps))
                                                 have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q4 q5
                                                 have q8 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q8
                                                 have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (max 1 r)) q9 (@Cash.Proof.ajs ℝ _ _ _)
                                                 have q11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 (And.left (@Cash.Rules.max_rule ℝ q2 1 r))
                                                 have q12 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q11 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q8 (@Cash.Proof.azl ℝ _ _))
                                                 have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (max 1 r) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q15 := fun (q1 : ¬0 < max 1 r) => have q7 := (@Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q6 (Cash.Proof.negLT _ _ _ q1) :);
                                                   have q14 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q12 q13 :); (Cash.Proof.hfalse q14 :)
                                                 exact Classical.byContradiction q15))
  exact ⟨a,h ▸ le_max_right _ _⟩

namespace Yard
variable {A : Type*} [CommRing A] [Algebra L A]
  (Y : Yard L A)

def Bound (z : A) := ∃ a, Y.High z a

def bounded : Subalgebra L A where
  carrier := {z | Y.Bound z}
  algebraMap_mem' r := by
    obtain ⟨a,h⟩ := exp_bound ‖r‖
    exact ⟨a,Y.scalar r a h⟩
  add_mem' := by
    rintro _ _ ⟨a,h⟩ ⟨b,g⟩
    exact ⟨min a b,Y.add (Y.weaken h (min_le_left ..)) (Y.weaken g (min_le_right ..))⟩
  mul_mem' := by
    rintro _ _ ⟨a,h⟩ ⟨b,g⟩
    exact ⟨_,Y.mul h g⟩

def Part := {z // Y.Bound z}

instance : CommRing Y.Part := inferInstanceAs (CommRing Y.bounded)
instance : Algebra L Y.Part := inferInstanceAs (Algebra L Y.bounded)

def out : Y.Part →ₐ[L] A := Y.bounded.val

lemma inj_out : Function.Injective Y.out := Subtype.val_injective

lemma bound (x : Y.Part) : Y.Bound (Y.out x) := x.2

def gauge (x : Y.Part) : ℝ := sInf {r | ∃ a, Y.High (Y.out x) a ∧ exp (-a) = r}

lemma gauge_lower (x : Y.Part) {r} (h : ∀ a, Y.High (Y.out x) a → r ≤ exp (-a)) :
    r ≤ Y.gauge x := by
  obtain ⟨a,ha⟩ := Y.bound x
  refine le_csInf ⟨_,a,ha,rfl⟩ ?_
  rintro _ ⟨b,hb,rfl⟩; exact h b hb

lemma gauge_nn (x : Y.Part) : 0 ≤ Y.gauge x := Y.gauge_lower x (by intros; positivity)

lemma gauge_le {x : Y.Part} {a} (h : Y.High (Y.out x) a) : Y.gauge x ≤ exp (-a) := by
  refine csInf_le ⟨0,?_⟩ ⟨a,h,rfl⟩
  rintro _ ⟨b,-,rfl⟩; exact (Real.exp_pos _).le

lemma of_gauge {x : Y.Part} {a} (h : Y.gauge x < exp (-a)) : Y.High (Y.out x) a := by
  by_contra hn
  refine h.not_ge (Y.gauge_lower x fun b hb => ?_)
  rw [Real.exp_le_exp,neg_le_neg_iff]
  exact le_of_not_ge fun hab => hn (Y.weaken hb hab)

lemma gauge_add (x y : Y.Part) : Y.gauge (x+y) ≤ max (Y.gauge x) (Y.gauge y) := by
  refine exp_test ((Y.gauge_nn x).trans (le_max_left ..)) fun a h => Y.gauge_le ?_
  rw [map_add]
  exact Y.add (Y.of_gauge (max_lt_iff.mp h).1) (Y.of_gauge (max_lt_iff.mp h).2)

lemma gauge_neg (x : Y.Part) : Y.gauge (-x) ≤ Y.gauge x :=
  Y.gauge_lower x fun _ h => Y.gauge_le (by rw [map_neg]; exact Y.neg h)

lemma gauge_mul (x y : Y.Part) : Y.gauge (x*y) ≤ Y.gauge x * Y.gauge y := by
  refine exp_close (Y.gauge_nn x) (P := fun r => _ ≤ r * _)
      (isClosed_le continuous_const (continuous_id'.mul continuous_const)) ?_
  intro a h
  refine exp_close (Y.gauge_nn y) (P := fun r => _ ≤ _ * r)
      (isClosed_le continuous_const (continuous_const.mul continuous_id')) ?_
  intro b g
  rw [← Real.exp_add,← neg_add]
  exact Y.gauge_le (by rw [map_mul]; exact Y.mul (Y.of_gauge h) (Y.of_gauge g))

def seminorm : AddGroupSeminorm Y.Part where
  toFun := Y.gauge
  map_zero' := le_antisymm
    (exp_test le_rfl (fun a _ => Y.gauge_le (by rw [map_zero]; exact Y.high_zero a)))
    (Y.gauge_nn _)
  add_le' x y := (Y.gauge_add x y).trans (by (set_option backward.isDefEq.respectTransparency false in
                                              rename_i qi1 qi2 qi3
                                              let q2 := gauge Y x
                                              let q3 := gauge Y y
                                              let q4 := max q2 q3
                                              let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                              have q7 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q7
                                              have q9 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps))
                                              have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q8 q9
                                              have q12 := fun (q5 : max q2 q3 = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q10 q5
                                              have q15 := fun (q13 : max q2 q3 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ q3 q4 _ _ _ (@Cash.Proof.normAtom ℝ _ q3) q8 (@Cash.Proof.ajs ℝ _ _ _)) q13
                                              have q16 := And.right (And.right (@Cash.Rules.max_rule ℝ q6 q2 q3))
                                              have q18 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.ajs ℝ _ _ _)
                                              have q19 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q20 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q21 := Cash.Proof.both _ _ _ _ _ _ _ q19 q20 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                              have q22 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
                                              have q23 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)))
                                                (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
                                              have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) (Cash.Proof.normNeg _ _ _ q18 q21) (Cash.Proof.right0 _ _ _ _ _ q22 q23)
                                              have q26 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (@gauge_nn L qi1 A qi2 qi3 Y y)
                                              have q30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (@gauge_nn L qi1 A qi2 qi3 Y x)
                                              have q33 := fun (q1 : ¬q4 ≤ q2 + q3) => have q25 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q24 (Cash.Proof.negLE _ _ _ q1) :); have q27 := (Cash.Proof.hadd _ _ _ _ _ q25 q26
                                                (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q29 := (fun
                                                (q17 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                (Cash.Proof.pre q2 1 Cash.Proof.eps)))) => have q28 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q17 q27 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q20
                                                (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q28 :) :); have q31 := (Cash.Proof.hadd _ _ _ _ _ q30 q25 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q20 (@Cash.Proof.azr ℝ _ _)) :);
                                                have q32 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Or.resolve_left (Or.imp q12 q15 q16) q29) q31 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q19
                                                (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q32 :)
                                              exact Classical.byContradiction q33))
  neg' x := le_antisymm (Y.gauge_neg x) (by simpa using Y.gauge_neg (-x))

instance : SeminormedCommRing Y.Part :=
  { (inferInstance : CommRing Y.Part), Y.seminorm.toSeminormedAddCommGroup with
    norm_mul_le := Y.gauge_mul }

lemma norm_le {x : Y.Part} {a} (h : Y.High (Y.out x) a) : ‖x‖ ≤ exp (-a) := Y.gauge_le h

lemma of_lt {x : Y.Part} {a} (h : ‖x‖ < exp (-a)) : Y.High (Y.out x) a := Y.of_gauge h

lemma norm_map (r : L) : ‖algebraMap L Y.Part r‖ ≤ ‖r‖ :=
  exp_test (norm_nonneg _) fun a h => Y.norm_le (by rw [AlgHom.commutes]; exact Y.scalar r a h.le)

instance : NormedAlgebra L Y.Part where
  norm_smul_le r z := by
    rw [Algebra.smul_def]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (Y.norm_map _) (norm_nonneg _))

lemma unit : ‖(1 : Y.Part)‖ ≤ 1 := by simpa using Y.norm_map 1

lemma ultra (x y : Y.Part) : ‖x+y‖ ≤ max ‖x‖ ‖y‖ := Y.gauge_add x y
lemma power (x : Y.Part) (n : ℕ) (hn : 0 < n) : ‖x^n‖ = ‖x‖^n := by
  refine (norm_pow_le' x hn).antisymm (exp_test (norm_nonneg _) fun a h => ?_)
  obtain ⟨d,rfl⟩ : ∃ d : ℝ, a = n*d := ⟨a/n, by (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 := Nat.cast n * (a / Nat.cast n)
                                                 let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                 let q5 : ℝ := Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps
                                                 have q6 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast n)) q6
                                                 have q8 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                                 have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q7 q8
                                                 have q11 := fun (q3 : @Eq ℝ (Nat.cast n) 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q9 q3
                                                 let q13 : ℝ := Cash.Proof.pre (Nat.cast n)⁻¹ 1 Cash.Proof.eps
                                                 have q14 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q13)
                                                 have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                                                 have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast n)) (@Cash.Proof.normAtom ℝ q4 ((Nat.cast n)⁻¹)) q15
                                                 let q17 := Cash.Proof.pre (Nat.cast n) 1 q13
                                                 have q18 := @Cash.Proof.cLeaf ℝ q4 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (Cash.Proof.normNeg _ _ _ q16 q18) (@Cash.Proof.aj ℝ _ _ _)
                                                 have q21 := fun (q12 : HMul.hMul (α := ℝ) (Nat.cast n) (Nat.cast n)⁻¹ = OfNat.ofNat (nat_lit 1)) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q19 q12
                                                 have q22 := And.right (@Cash.Rules.inv_rule ℝ q4 (Nat.cast n))
                                                 have q23 := Or.imp q11 q21 (And.right (And.right (And.right q22)))
                                                 have q25 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                 have q26 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q4) (@Cash.Proof.normOne ℝ q4) q25
                                                 have q27 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q28 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q26 q27
                                                 let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                                                 have q30 := @Cash.Proof.ajs ℝ q4 q29 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                 have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast n)) q28 q30
                                                 have q32 := @Cash.Proof.sendGap ℝ q4 ℕ (Cash.embeddingNat ℝ) 0 n rfl hn
                                                 have q33 := Cash.Proof.right0 _ _ _ _ _ q27 (@Cash.Proof.azl ℝ q4 q29)
                                                 have q34 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q31 q32) q33
                                                 have q35 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q37 := fun (q24 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)) => have q36 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q24 q34 q35 :); (Cash.Proof.hfalse q36 :)
                                                 let q38 := Cash.Proof.pre a 1 Cash.Proof.eps
                                                 have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q38) rfl
                                                 have q40 := @Cash.Proof.preR ℝ _ a q17 Cash.Proof.eps q17 1 (@Cash.Proof.epsR ℝ q4 q17)
                                                 have q41 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q40 (@Eq.refl Bool true)
                                                 let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
                                                 let q43 := Cash.Proof.pre a 1 q17
                                                 let q44 := Cash.Proof.leaf ⟨0, 1, 0⟩ q43
                                                 have q45 := Cash.Proof.mulL _ _ _ _ _ _ q39 q41 (@Cash.Proof.ajs ℝ q4 q42 q44)
                                                 have q46 := Cash.Proof.heqMul _ _ _ (Or.resolve_left q23 q37) q45
                                                 have q47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q43) (@Eq.refl Bool true)
                                                 have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q38) rfl
                                                 let q49 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
                                                 let q50 := Cash.Proof.leaf ⟨0, 1, 0⟩ q38
                                                 have q51 := Cash.Proof.mulL _ _ _ _ _ _ q47 q48 (@Cash.Proof.aj ℝ q4 q49 q50)
                                                 have q53 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q13)
                                                 have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
                                                 have q55 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 a) (@Cash.Proof.normAtom ℝ q4 ((Nat.cast n)⁻¹)) q54
                                                 have q56 := Eq.trans (@Cash.Rules.div_rule ℝ q4 a (Nat.cast n)) q55
                                                 have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR a _ _ _ 1 q14) rfl
                                                 have q58 := @Cash.Proof.normMul ℝ _ (Nat.cast n) (a / Nat.cast n) q29 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 q13)) q49 (@Cash.Proof.normAtom ℝ q4 (Nat.cast n)) q56 q57
                                                 have q59 := @Cash.Proof.cLeaf ℝ q4 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q60 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 a) q59
                                                 have q61 := Cash.Proof.normSub _ _ _ _ _ q58 q60 (@Cash.Proof.aj ℝ q4 q49 q50)
                                                 have q62 := fun (q52 : Cash.Proof.cmp Cash.Proof.Kind.gt a q2) => Cash.Proof.certify _ _ _ _ q61 q52
                                                 have q64 := @Cash.Proof.cLeaf ℝ q4 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 let q65 := Cash.Proof.node q44 q42
                                                 have q66 := @Cash.Proof.normSub ℝ _ a q2 q42 q44 q65 (@Cash.Proof.normAtom ℝ q4 a) (@Cash.Proof.normNeg ℝ _ q2 q49 q44 q58 q64) (@Cash.Proof.ajs ℝ q4 q42 q44)
                                                 have q67 := fun (q63 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 a) => Cash.Proof.certify _ _ _ _ q66 q63
                                                 have q69 := @Cash.Proof.cLeaf ℝ q4 q38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q70 := Cash.Proof.both _ _ _ _ _ _ _ q64 q69 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                 have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q43) rfl
                                                 have q72 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q38) rfl
                                                 have q73 := @Cash.Proof.mulL ℝ _ q49 q50 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q44 q42 q65 q71 q72 (@Cash.Proof.aj ℝ q4 q44 q42)
                                                 have q74 := @Cash.Proof.heqMul ℝ _ (Cash.Proof.node q49 q50) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q65 (Cash.Proof.heqMul _ _ _ q46 q51) q73
                                                 have q76 := fun (q68 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q49 q50)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q68 q74 q70)
                                                 have q79 := fun (q1 : ¬a = q2) => have q77 := (Or.resolve_left (Or.imp q62 q67 (Cash.Proof.neCases _ _ _ q1)) q76 :); have q78 := (Cash.Proof.hadd _ _ _ _ _
                                                   (Cash.Proof.heqMul _ _ _ q46 q51) q77 q70 :); (Cash.Proof.hfalse q78 :)
                                                 exact Classical.byContradiction q79)⟩
  obtain ⟨b,hb⟩ := Y.bound x
  have hh := Y.of_lt h
  rw [map_pow] at hh
  rw [← mul_neg,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (Y.norm_le (Y.root n hn hb hh)) _

end Yard
end OAI.NumberTheory.RankCircuits.Virtual
