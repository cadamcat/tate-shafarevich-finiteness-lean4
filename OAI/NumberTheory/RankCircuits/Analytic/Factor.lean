-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Analytic.Gauge
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.GScan

open Real
open scoped ComplexConjugate

/-- Taylor coefficient at zero. -/
def T (f : ℂ → ℂ) (n : ℕ) := iteratedDeriv n f 0 / n.factorial

private lemma fact_ne (n : ℕ) : (n.factorial : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

lemma T_pow (x : ℂ) (j k : ℕ) :
    T (fun z ↦ (x+z)^j) k = (j.choose k : ℂ) * x^(j-k) := by
  rw [T, iteratedDeriv_comp_const_add k (·^j)]
  beta_reduce
  rw [add_zero, iteratedDeriv_pow,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  rw [div_eq_iff (fact_ne _)]
  ring

lemma T_mul (n : ℕ) {f g : ℂ → ℂ} (hf : ContDiffAt ℂ n f 0) (hg : ContDiffAt ℂ n g 0) :
    T (f*g) n = ∑ q ∈ Finset.range (n+1), T f q * T g (n-q) := by
  unfold T
  rw [iteratedDeriv_mul hf hg, Finset.sum_div]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [Nat.cast_choose ℂ (Nat.le_of_lt_succ (Finset.mem_range.mp hq))]
  rw [div_eq_iff (fact_ne _)]
  ring

lemma T_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) (n : ℕ) (h C : ℝ)
    (hb : ∀ z : ℂ, ‖z‖ = exp h → ‖f z‖ ≤ exp (C+n*h)) :
    ‖T f n‖ ≤ exp C := by
  rw [T, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (exp_pos h)
    hf.diffContOnCl (fun z hz ↦ hb z (by simpa using hz))).trans ?_
  rw [exp_add, exp_nat_mul]
  field_simp; exact le_rfl

lemma T_translate (y v : ℂ) (j k : ℕ) :
    T (fun z ↦ (y + v + z)^j) k =
      ∑ p ∈ Finset.range (j+1),
        ((j.choose p : ℂ) * v^(j-p)) * T (fun z ↦ (y + z)^p) k := by
  let F (p : ℕ) (z : ℂ) := ((j.choose p : ℂ) * v^(j-p)) * (y + z)^p
  have hf : ∀ p, ContDiffAt ℂ k (F p) 0 := by unfold F; intro; fun_prop
  have e : (fun z ↦ (y + v + z)^j) =
      fun z ↦ ∑ p ∈ Finset.range (j+1), F p z := by
    funext z
    rw [add_right_comm, add_pow]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    unfold F; ring
  rw [e, T, iteratedDeriv_fun_sum (fun p _ ↦ hf p), Finset.sum_div]
  unfold F
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, T]
  ring

def atom (t : ℝ) (y : ℂ) (p : ℕ) (z : ℂ) :=
  (y+z)^p * Complex.exp (-(t * (conj y * z)))

def tail (t : ℝ) (y : ℂ) (z : ℂ) :=
  Complex.exp (t * (conj y * z))

/-- Middle of the shift, sandwiched between gauges. -/
def core (t g : ℝ) (y : ℂ) (p q : ℕ) :=
  (exp (-(G t (2*g) p) + G t g q) : ℂ) * T (atom t y p) q

/-- Input side: knows the forecast v after scaling down. -/
def left (t g r : ℝ) (v : ℂ) (j p : ℕ) :=
  (exp (r*j + G t (2*g) p) : ℂ) * ((j.choose p : ℂ) * v^(j-p))

def right (t g r : ℝ) (y : ℂ) (k q : ℕ) :=
  (exp (-r*k - G t g q) : ℂ) * T (tail t y) (k-q)

lemma factor {t g r : ℝ} {y v x : ℂ} (hx : x = exp r * (y + v)) (j k : ℕ) :
    (j.choose k : ℂ) * x^(j-k) =
      ∑ p ∈ Finset.range (j+1), ∑ q ∈ Finset.range (k+1),
        core t g y p q * left t g r v j p * right t g r y k q := by
  have e : (j.choose k : ℂ) * x^(j-k) =
      exp (r * (j-k : ℝ)) * T (fun z ↦ (y + v + z)^j) k := by
    rw [T_pow, hx, mul_pow]
    rcases le_or_gt k j with h|h
    · rw [← Nat.cast_sub h, mul_comm r, exp_nat_mul, Complex.ofReal_pow]
      ring
    · rw [Nat.choose_eq_zero_of_lt h]
      simp
  rw [e, T_translate, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have ep : (fun z ↦ (y + z)^p) = atom t y p * tail t y := by
    funext z
    rw [Pi.mul_apply, atom, tail, mul_assoc, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, mul_one]
  rw [ep, T_mul k (by unfold atom; fun_prop) (by unfold tail; fun_prop),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have eg : exp (r * (j-k : ℝ)) =
      exp (-(G t (2*g) p) + G t g q) * exp (r*j + G t (2*g) p) *
        exp (-r*k - G t g q) := by
    rw [← exp_add, ← exp_add]
    congr 1; ring
  rw [eg, Complex.ofReal_mul, Complex.ofReal_mul, core, left, right]
  ring

variable {t g : ℝ}


set_option maxHeartbeats 4000000 in
/-- Middle cost exactly captures phase cancellation. -/
lemma core_bound (ht : 0 < t) (hg : 10 ≤ g) {y : ℂ} (hy : ‖y‖ ≤ 2 * exp g)
    (p q : ℕ) :
    ‖core t g y p q‖ ≤ exp (t * (‖y‖^2 + exp (-g))/2) := by
  (set_option backward.isDefEq.respectTransparency false in
   have qq2 := @Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g
   have qq3 := @Cash.Proof.normNat ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) 10
   have qq4 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have qq5 := @Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ qq3 qq4
   have qq6 := @Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 10, 0⟩) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))
   have qq7 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq2 qq5 qq6
   have qq8 := @Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge _ _ _ qq7 hg
   have qq9 := @Cash.Proof.hpos ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) rfl
   have qq10 := @Cash.Proof.hpos ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨10, 0, 0⟩) rfl
   have qq11 := @Cash.Proof.epsL ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))
   have qq12 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) qq11 rfl
   have qq13 := @Cash.Proof.hmul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq9 qq10 qq12
   have qq14 := @Cash.Proof.normZero ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
   have qq15 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq16 := @Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ qq2 qq15
   have qq17 := @Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq18 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq14 qq16 qq17
   have qq20 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨10, 0, 0⟩) (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq22 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })) (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
   have qq23 := @Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.z ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))
   have qq24 := @Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ qq22 qq15 qq23
   have qq27 := fun (qq1 : ¬0 ≤ g) => have qq19 := (@Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt _ _ _ qq18 (Cash.Proof.negLE _ _ _ qq1) :); have qq21 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt _ _ _ _ qq13 qq19 qq20 :); have qq25 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ Cash.Proof.Kind.gt _ _ _ qq8 qq21 qq24 :); (@Cash.Proof.hfalse _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) qq25 :)
   have qq30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have qq33 := @congrArg _ Prop _ _ (fun _a => ‖_a‖ ≤ rexp (t * (‖y‖ ^ 2 + rexp (-g)) / 2)) (core.eq_1 t g y p q)
   have qq34 := @NormedDivisionRing.toNormMulClass ℂ NormedField.toNormedDivisionRing
   have qq35 := @norm_mul _ _ _ qq34 (Complex.ofReal (rexp (-G t (2 * g) p + G t g q))) (T (atom t y p) q)
   have qq36 := @congrArg _ Prop _ _ (fun _a => _a ≤ rexp (t * (‖y‖ ^ 2 + rexp (-g)) / 2)) qq35
   have qq37 := Complex.norm_of_nonneg (LT.lt.le (exp_pos (-G t (2 * g) p + G t g q)))
   have qq38 := @congrArg _ Prop _ _ (fun _a => _a * ‖T (atom t y p) q‖ ≤ rexp (t * (‖y‖ ^ 2 + rexp (-g)) / 2)) qq37
   have qq39 := @IsStrictOrderedRing.toPosMulStrictMono _ _ _ instIsStrictOrderedRing
   have qq40 := @PosMulReflectLE.toPosMulReflectLT _ _ _ (@PosMulStrictMono.toPosMulReflectLE _ _ _ _ qq39)
   have qq41 := @le_div_iff₀' _ _ _ qq40 (‖T (atom t y p) q‖) (rexp (t * (‖y‖ ^ 2 + rexp (-g)) / 2)) _ (exp_pos (-G t (2 * g) p + G t g q))
   have qq42 := @congrArg _ Prop _ _ (fun _a => _a) (Eq.symm (propext qq41))
   have qq43 := exp_sub (t * (‖y‖ ^ 2 + rexp (-g)) / 2) (-G t (2 * g) p + G t g q)
   have qq44 := @congrArg _ Prop _ _ (fun _a => ‖T (atom t y p) q‖ ≤ _a) (Eq.symm qq43)
   have qq45 := @differentiable_id ℂ DenselyNormedField.toNontriviallyNormedField ℂ Complex.instNormedAddCommGroup.toAddCommGroup RCLike.innerProductSpace.toModule PseudoMetricSpace.toUniformSpace.toTopologicalSpace
   have qq46 := @Differentiable.const_add _ _ _ _ _ _ _ _ (fun y => y) y qq45
   have qq47 := @Differentiable.const_mul _ _ _ _ _ _ _ _ (fun y => y) qq45 (DFunLike.coe (starRingEnd ℂ) y)
   have qq48 := Differentiable.fun_neg (Differentiable.const_mul qq47 (Complex.ofReal t))
   have qq49 := Differentiable.fun_mul (Differentiable.fun_pow qq46 p) (Differentiable.cexp qq48)
   have qq55 := @NormedDivisionRing.to_normOneClass ℂ NormedField.toNormedDivisionRing
   have qq63 := @IsOrderedRing.toMulPosMono _ _ _ instIsOrderedRing
   have qq65 := @Cash.Proof.normNat ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) 2
   have qq66 := @Cash.Proof.epsL ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))
   have qq67 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq66 rfl
   have qq68 := @Cash.Proof.normMul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq65 qq2 qq67
   have qq69 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq70 := @Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ qq68 qq69
   have qq71 := @Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 2, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq72 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq14 qq70 qq71
   have qq74 := @Cash.Proof.hpos ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 1⟩) rfl
   have qq75 := @Cash.Proof.epsR ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))
   have qq76 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) qq75 rfl
   have qq81 := fun (qq64 : ¬0 ≤ 2 * g) => have qq73 := (@Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt _ _ _ qq72 (Cash.Proof.negLE _ _ _ qq64) :);
     have qq77 := (@Cash.Proof.hmul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq73 qq74 qq76 :); have qq78 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq13 qq77 qq20 :); have qq79 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ Cash.Proof.Kind.gt _ _ _ qq8 qq78 qq24 :); (@Cash.Proof.hfalse _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) qq79 :)
   have qq87 := @Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖
   have qq99 := @Cash.Proof.hpos ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨88, 0, 0⟩) rfl
   have qq100 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨88, 0, 0⟩) (⟨88, 0, 0⟩) qq11 rfl
   have qq101 := @Cash.Proof.hmul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq9 qq99 qq100
   have qq102 := @Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g)
   have qq103 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq104 := @Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ qq103 qq15 qq23
   have qq105 := @Cash.Proof.normOne ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
   have qq106 := @Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))
   have qq107 := @Cash.Proof.normAdd _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq2 qq105 qq106
   have qq108 := @Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ qq107 qq104
   have qq109 := @Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))
   have qq110 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq102 qq108 qq109
   have qq111 := @Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge _ _ _ qq110 (add_one_le_exp g)
   have qq112 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq11 rfl
   have qq113 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq66 rfl
   have qq114 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq115 := @Cash.Proof.mulR _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ qq112 qq113 qq114
   have qq116 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 9⟩) (⟨0, 1, 0⟩) (⟨0, 1, 9⟩) qq75 rfl
   have qq117 := @Cash.Proof.preB _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g _ _ _ 1 1 qq11
   have qq118 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 9⟩) (⟨0, 1, 0⟩) (⟨0, 1, 9⟩) qq117 rfl
   have qq119 := @Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 9⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 9⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq120 := @Cash.Proof.mulR _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ qq116 qq118 qq119
   have qq121 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 9⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq122 := @Cash.Proof.aLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 9⟩) (⟨9, 0, 9⟩) rfl
   have qq123 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 9⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨9, 0, 9⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq124 := @Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ qq121 qq122 qq123
   have qq125 := @Cash.Proof.mulL _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ qq115 qq120 qq124
   have qq126 := @Cash.Proof.epsL ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))
   have qq127 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq126 rfl
   have qq128 := @Cash.Proof.preR _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) _ _ _ 1 qq75
   have qq129 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) qq128 rfl
   have qq130 := @Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 9⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))
   have qq131 := @Cash.Proof.mulL _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ qq127 qq129 qq130
   have qq132 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 9⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨9, 0, 9⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 9⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))
   have qq133 := @Cash.Proof.mulR _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ qq125 qq131 qq132
   have qq134 := @Cash.Proof.hpos ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 9⟩) rfl
   have qq135 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 0⟩) qq11 rfl
   have qq136 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) qq75 rfl
   have qq137 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 9⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq138 := @Cash.Proof.mulL _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ qq135 qq136 qq137
   have qq139 := @Cash.Proof.hmul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq8 qq134 qq138
   have qq140 := @Cash.Proof.hmul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge _ _ _ _ qq139 qq111 qq133
   have qq141 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨9, 0, 9⟩) (⟨10, 0, 0⟩) (⟨9, 0, 0⟩) qq75 rfl
   have qq142 := @Cash.Proof.epsR ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))
   have qq143 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨0, 1, 9⟩) (⟨10, 0, 0⟩) (⟨0, 1, 0⟩) qq142 rfl
   have qq144 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨10, 0, 0⟩) (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq145 := @Cash.Proof.mulL _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ qq12 qq143 qq144
   have qq146 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨10, 0, 0⟩) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨9, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq147 := @Cash.Proof.mulL _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ qq145 qq141 qq146
   have qq148 := @Cash.Proof.epsR ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq149 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) qq148 rfl
   have qq150 := @Cash.Proof.epsR ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))
   have qq151 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) qq150 rfl
   have qq152 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 10, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq153 := @Cash.Proof.mulL _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ qq149 qq151 qq152
   have qq154 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨10, 0, 0⟩) (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨9, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 10, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))
   have qq155 := @Cash.Proof.mulL _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ qq147 qq153 qq154
   have qq156 := @Cash.Proof.hmul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge _ _ _ _ qq140 qq10 qq155
   have qq157 := @Cash.Proof.aLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })) (⟨88, 0, 0⟩) (⟨10, 0, 0⟩) (⟨98, 0, 0⟩) rfl
   have qq158 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨98, 0, 0⟩) (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq159 := @Cash.Proof.right0 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq157 qq158
   have qq160 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨98, 0, 0⟩) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨9, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq161 := @Cash.Proof.right0 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq159 qq160
   have qq162 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨98, 0, 0⟩) (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨9, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 10, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))
   have qq163 := @Cash.Proof.right0 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq161 qq162
   have qq164 := @Cash.Proof.hadd _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq101 qq156 qq163
   have qq165 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq11 rfl
   have qq166 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 9⟩) (⟨0, 1, 9⟩) qq66 rfl
   have qq167 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 9⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq168 := @Cash.Proof.mulR _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ qq165 qq166 qq167
   have qq169 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨0, 1, 9⟩) (⟨1, 0, 0⟩) (⟨0, 1, 9⟩) qq75 rfl
   have qq170 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨0, 1, 9⟩) (⟨0, 1, 9⟩) (⟨1, 0, 99⟩) qq117 rfl
   have qq171 := @Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 9⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 99⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq172 := @Cash.Proof.mulR _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ qq169 qq170 qq171
   have qq173 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 99⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq174 := @Cash.Proof.aLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨0, 1, 9⟩) (⟨0, 1, 9⟩) (⟨0, 1, 4⟩) rfl
   have qq175 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 99⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 4⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq176 := @Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ qq173 qq174 qq175
   have qq177 := @Cash.Proof.mulL _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ qq168 qq172 qq176
   have qq178 := @Cash.Proof.hsq _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ qq177
   have qq179 := @Cash.Proof.hpos ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨100, 0, 0⟩) rfl
   have qq180 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨0, 1, 4⟩) (⟨100, 0, 0⟩) (⟨0, 20, 0⟩) qq75 rfl
   have qq181 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) qq11 rfl
   have qq182 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 99⟩) (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) qq142 rfl
   have qq183 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨100, 0, 0⟩) (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq184 := @Cash.Proof.mulL _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ qq181 qq182 qq183
   have qq185 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨100, 0, 0⟩) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 20, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq186 := @Cash.Proof.mulL _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ qq184 qq180 qq185
   have qq187 := @Cash.Proof.hmul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq178 qq179 qq186
   have qq188 := @Cash.Proof.aLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })) (⟨98, 0, 0⟩) (⟨100, 0, 0⟩) (⟨198, 0, 0⟩) rfl
   have qq189 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq190 := @Cash.Proof.azr ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨198, 0, 0⟩) (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))
   have qq191 := @Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ qq188 qq189 qq190
   have qq192 := @Cash.Proof.aLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨9, 0, 0⟩) (⟨0, 20, 0⟩) (⟨0, 11, 0⟩) rfl
   have qq193 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨198, 0, 0⟩) (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 11, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq194 := @Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ qq191 qq192 qq193
   have qq195 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨198, 0, 0⟩) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 11, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 10, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))
   have qq196 := @Cash.Proof.left0 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq194 qq195
   have qq197 := @Cash.Proof.hadd _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq164 qq187 qq196
   have qq198 := @Cash.Proof.hpos ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨8, 0, 0⟩) rfl
   have qq199 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) qq150 rfl
   have qq200 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) qq11 rfl
   have qq201 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) qq75 rfl
   have qq202 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 8, 0⟩) (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 8, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq203 := @Cash.Proof.mulL _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ qq200 qq201 qq202
   have qq204 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 8, 0⟩) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 8, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨8, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq205 := @Cash.Proof.mulL _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ qq203 qq199 qq204
   have qq206 := @Cash.Proof.hmul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq111 qq198 qq205
   have qq207 := @Cash.Proof.preB _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) _ _ _ 1 1 qq11
   have qq208 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq207 rfl
   have qq209 := @Cash.Proof.normMul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq102 qq102 qq208
   have qq210 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq211 := @Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ qq209 qq210
   have qq215 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq126 rfl
   have qq216 := @Cash.Proof.normMul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq65 qq102 qq215
   have qq217 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq218 := @Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ qq87 qq217
   have qq219 := @Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨2, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq220 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq216 qq218 qq219
   have qq221 := @Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge _ _ _ qq220 hy
   have qq255 := @Cash.Proof.aLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
   have qq265 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 8, 0⟩) (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq269 := @Cash.Proof.aLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨8, 0, 0⟩) (⟨3, 0, 0⟩) (⟨11, 0, 0⟩) rfl
   have qq275 := @Cash.Proof.aLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })) (⟨198, 0, 0⟩) (⟨0, 8, 0⟩) (⟨190, 0, 0⟩) rfl
   have qq276 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨190, 0, 0⟩) (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq277 := @Cash.Proof.right0 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq275 qq276
   have qq278 := @Cash.Proof.aLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨0, 11, 0⟩) (⟨0, 8, 0⟩) (⟨0, 19, 0⟩) rfl
   have qq283 := @Cash.Proof.aLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨0, 10, 0⟩) (⟨11, 0, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq290 := @Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ qq14 qq23
   have qq291 := @Cash.Proof.azr ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq292 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq102 qq290 qq291
   have qq293 := @Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt _ _ _ qq292 (exp_pos g)
   have qq294 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq150 rfl
   have qq295 := @Cash.Proof.preL _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) _ _ _ 1 qq66
   have qq296 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq295 rfl
   have qq297 := @Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))
   have qq298 := @Cash.Proof.mulR _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ qq294 qq296 qq297
   have qq299 := @Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq300 := @Cash.Proof.mulR _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ qq298 qq208 qq299
   have qq301 := @Cash.Proof.hmul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq293 qq111 qq300
   have qq307 := @Cash.Proof.hpos ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨19, 0, 0⟩) rfl
   have qq308 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨0, 10, 0⟩) (⟨19, 0, 0⟩) (⟨0, 190, 0⟩) qq11 rfl
   have qq309 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨19, 0, 0⟩) (⟨19, 0, 0⟩) qq75 rfl
   have qq310 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 190, 0⟩) (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨19, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq311 := @Cash.Proof.mulL _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ qq308 qq309 qq310
   have qq312 := @Cash.Proof.hmul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq8 qq307 qq311
   have qq315 := @Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨19, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq316 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 190, 0⟩) (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨19, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))
   have qq317 := @Cash.Proof.right1 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq315 qq316
   have qq324 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })) (⟨190, 0, 0⟩) (⟨0, 190, 0⟩) rfl
   have qq325 := @Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq326 := @Cash.Proof.left0 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq324 qq325
   have qq327 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨0, 19, 0⟩) (⟨19, 0, 0⟩) rfl
   have qq328 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq335 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq337 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq374 := @Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t
   have qq375 := @Cash.Proof.azr ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq376 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq374 qq290 qq375
   have qq377 := @Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt _ _ _ qq376 ht
   have qq379 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq380 := @Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ qq16 qq379
   have qq381 := @Cash.Proof.aLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq382 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq70 qq380 qq381
   have qq387 := fun (qq378 : ¬-(2 * g) ≤ -g) => have qq383 := (@Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt _ _ _ qq382 (Cash.Proof.negLE _ _ _ qq378) :);
     have qq384 := (@Cash.Proof.hadd _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt _ _ _ _ qq13 qq383 qq20 :); have qq385 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ Cash.Proof.Kind.gt _ _ _ qq8 qq384 qq24 :); (@Cash.Proof.hfalse _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) qq385 :)
   have qq388 := Iff.mpr (@exp_le_exp (-(2 * g)) (-g)) (Classical.byContradiction qq387)
   have qq389 := @Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-g))
   have qq390 := @Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-(2 * g)))
   have qq391 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-(2 * g))) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq392 := @Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ qq390 qq391
   have qq393 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-g)) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-(2 * g))) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq394 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq389 qq392 qq393
   have qq395 := @Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge _ _ _ qq394 qq388
   have qq396 := @Cash.Proof.epsL ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-g)) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))
   have qq397 := @Cash.Proof.preL _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t _ _ _ 1 qq396
   have qq398 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq397 rfl
   have qq399 := @Cash.Proof.epsL ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-(2 * g))) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))
   have qq400 := @Cash.Proof.preL _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t _ _ _ 1 qq399
   have qq401 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq400 (@Eq.refl Bool true)
   have qq402 := @Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-g)) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-(2 * g))) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))
   have qq403 := @Cash.Proof.mulR _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ qq398 qq401 qq402
   have qq404 := @Cash.Proof.hmul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq377 qq395 qq403
   have qq405 := @Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (G t (2 * g) p)
   have qq410 := @Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖
   have qq411 := @Cash.Proof.normPowOne _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ qq410
   have qq412 := @Cash.Proof.preB _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ _ _ _ 1 1 qq11
   have qq413 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq412 rfl
   have qq414 := @Cash.Proof.powDouble _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ qq411 qq413
   have qq427 := @Cash.Proof.epsL ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))
   have qq428 := @Cash.Proof.preL _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t _ _ _ 1 qq427
   have qq429 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq428 rfl
   have qq437 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq400 rfl
   have qq443 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq11 rfl
   have qq444 := @Cash.Proof.invConst _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ qq65 qq443
   have qq445 := @Cash.Proof.epsR ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-(2 * g))) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq446 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq445 (@Eq.refl Bool true)
   have qq453 := @Cash.Proof.epsR ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq454 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq453 rfl
   have qq461 := @Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (G t (2 * g) p) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 1⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))
   have qq471 := @Cash.Proof.azr ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 1⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-(2 * g))) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))
   have qq476 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-g)) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq477 := @Cash.Proof.normAdd _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq414 qq389 qq476
   have qq478 := @Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-g)) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))
   have qq479 := @Cash.Proof.mulR _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ qq429 qq398 qq478
   have qq480 := @Cash.Proof.normMul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq374 qq477 qq479
   have qq481 := @Cash.Proof.epsR ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-g)) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq482 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq481 rfl
   have qq483 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 1⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-g)) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 1⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))
   have qq484 := @Cash.Proof.mulL _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ qq482 qq454 qq483
   have qq485 := @Cash.Proof.normMul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq480 qq444 qq484
   have qq486 := @Cash.Rules.div_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (t * (‖y‖ ^ 2 + rexp (-g))) 2
   have qq487 := @Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q)
   have qq502 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (G t (2 * g) p) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq503 := @Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ qq405 qq502
   have qq509 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (G t (2 * g) p) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq512 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 1⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-g)) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 1⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (G t (2 * g) p) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
   have qq522 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-g)) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have qq523 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have qq524 := @Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ qq522 qq523 qq23
   have qq525 := @Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ qq524 qq502 qq23
   have qq528 := @Cash.Proof.azr ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 1⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-g)) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))
   have qq529 := @Cash.Proof.right1 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq523 qq528
   have qq530 := @Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ qq529 qq502 qq528
   have qq531 := @Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 1⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-g)) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))
   have qq533 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 1⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-(2 * g))) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 1⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-g)) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))
   have qq537 := @Cash.Proof.hpos ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨2, 0, 0⟩) rfl
   have qq538 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) qq481 rfl
   have qq539 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) qq445 rfl
   have qq540 := @Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-(2 * g))) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-g)) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))
   have qq541 := @Cash.Proof.mulL _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ qq539 qq538 qq540
   have qq543 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-g)) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq544 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-(2 * g))) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq545 := @Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ qq544 qq543 qq23
   have qq558 := fun (qq28 : ℝ) (qq29 : |qq28| ≤ g ∧ G t g q = Nat.cast q * qq28 - t * (rexp qq28 ^ 2 / 2)) => have qq223 := (@Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|qq28|) :);
     have qq224 := (@Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|qq28|) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have qq225 := (@Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ qq223 qq224 :);
     have qq226 := (@Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|qq28|) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have qq227 := (@Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq2 qq225 qq226 :);
     have qq229 := (@Cash.Rules.abs_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) qq28 :); have qq230 := (@Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) qq28 :);
     have qq231 := (@Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) qq28 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have qq232 := (@Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ qq230 qq231 :);
     have qq233 := (@Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|qq28|) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) qq28 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have qq234 := (@Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq223 qq232 qq233 :);
     have qq235 := (@Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge _ _ _ qq234 (And.left (And.right qq229)) :); have qq236 := (@Cash.Proof.aj ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) qq28 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have qq237 := (@Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq230 qq16 qq236 :);
     have qq239 := (@Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|qq28|) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have qq240 := (@Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|qq28|) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have qq241 := (@Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ qq231 qq239 qq240 :);
     have qq243 := (@Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (|qq28|) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl :); have qq244 := (@Cash.Proof.both _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ qq243 qq15 qq23 :); have qq249 := (@Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) :);
     have qq250 := (@Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have qq251 := (@Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ qq249 qq250 :);
     have qq252 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have qq253 := (@Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq102 qq251 qq252 :);
     have qq256 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨3, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have qq257 := (@Cash.Proof.right0 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq255 qq256 :);
     have qq258 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨3, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have qq259 := (@Cash.Proof.left1 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq257 qq258 :);
     have qq270 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨11, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have qq271 := (@Cash.Proof.right0 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq269 qq270 :);
     have qq284 := (@Cash.Proof.right0 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq283 qq252 :); have qq285 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
     (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have qq286 := (@Cash.Proof.left1 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq284 qq285 :);
     have qq338 := (@Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl :); have qq406 := (@Cash.Proof.normPowOne _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ qq249 :);
     have qq407 := (@Cash.Proof.preB _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) _ _ _ 1 1 qq11 :); have qq408 := (@Cash.Proof.mLeaf _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq407 rfl :); have qq409 := (@Cash.Proof.powDouble _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ qq406 qq408 :); have qq415 := (@Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have qq416 := (@Cash.Proof.normAdd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq409 qq414 qq415 :); have qq430 := (@Cash.Proof.epsL ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) :); have qq431 := (@Cash.Proof.preL _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t _ _ _ 1 qq430 :); have qq432 := (@Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
     (⟨1, 0, 0⟩) qq431 rfl :); have qq433 := (@Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have qq434 := (@Cash.Proof.mulR _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ qq429 qq432 qq433 :);
     have qq451 := (@Cash.Proof.epsR ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have qq452 := (@Cash.Proof.mLeaf _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq451 rfl :); have qq455 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
     (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 1⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 1⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have qq456 := (@Cash.Proof.mulL _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ qq452 qq454 qq455 :); have qq462 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 1⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 1⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (G t (2 * g) p) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have qq463 := (@Cash.Proof.right1 _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq461 qq462 :); have qq473 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 1⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-(2 * g))) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 1⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 1⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (G t (2 * g) p) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))) :); have qq488 := (@Cash.Proof.epsL ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) qq28 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) :); have qq489 := (@Cash.Proof.preL _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q) _ _ _ 1 qq488 :); have qq490 := (@Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
     (⟨1, 0, 0⟩) qq489 rfl :); have qq491 := (@Cash.Proof.normMul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq487 qq230 qq490 :); have qq492 := (@Cash.Rules.div_rule ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28 ^ 2) 2 :); have qq493 := (@Cash.Proof.epsR ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) :); have qq494 := (@Cash.Proof.mLeaf _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq493 rfl :); have qq495 := (@Cash.Proof.normMul _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq409 qq444 qq494 :); have qq496 := (@Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩)
     (⟨1, 0, 1⟩) qq431 rfl :); have qq497 := (@Cash.Proof.normMul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq374 (Eq.trans qq492 qq495) qq496 :); have qq498 := (@Cash.Proof.cLeaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl :);
     have qq499 := (@Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ qq497 qq498 :); have qq500 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
     (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q) 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) qq28 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 1⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have qq501 := (@Cash.Proof.normSub _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq491 qq499 qq500 :); have qq504 := (@Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (G t (2 * g) p) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q) 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) qq28 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 1⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))) :); have qq505 := (@Cash.Proof.normAdd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq503 qq501 qq504 :); have qq506 := (@Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q) 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) qq28 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have qq507 := (@Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl :); have qq508 := (@Cash.Proof.both _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ qq506 qq507 qq23 :); have qq510 := (@Cash.Proof.both _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ qq508 qq509 qq23 :); have qq511 := (@Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ qq505 qq510 :);
     have qq513 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q) 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) qq28 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 1⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 1⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-g)) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 1⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (G t (2 * g) p) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have qq514 := (@Cash.Proof.right1 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq512 qq513 :);
     have qq515 := (@Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ (Eq.trans qq486 qq485) qq511 qq514 :); have qq516 := (@Cash.Proof.cLeaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast q) 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) qq28 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl :); have qq517 := (@Cash.Proof.azl ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 1⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have qq518 := (@Cash.Proof.left0 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq516 qq517 :);
     have qq519 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 1⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 1⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-g)) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 1⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (G t (2 * g) p) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have qq520 := (@Cash.Proof.left0 _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq518 qq519 :); have qq521 := (@Cash.Proof.normAdd _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq515 qq491 qq520 :);
     have qq526 := (@Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ qq498 qq525 qq23 :); have qq527 := (@Cash.Proof.normNeg _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ qq521 qq526 :); have qq532 := (@Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ qq498 qq530 qq531 :);
     have qq534 := (@Cash.Proof.left1 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq532 qq533 :); have qq556 := (fun (qq31 : |qq28| ≤ g) (qq32 : G t g q = Nat.cast q * qq28 - t * (rexp qq28 ^ 2 / 2)) =>
     have qq228 := (@Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge _ _ _ qq227 qq31 :); have qq247 := (fun (qq222 : ¬qq28 ≤ g) => have qq238 := (@Cash.Proof.certify _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt _ _ _ qq237 (Cash.Proof.negLE _ _ _ qq222) :); have qq242 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq238 qq235 qq241 :); have qq245 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ Cash.Proof.Kind.gt _ _ _ qq228 qq242 qq244 :); (@Cash.Proof.hfalse _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) qq245 :) :);
     have qq248 := (Iff.mpr (@exp_le_exp qq28 g) (Classical.byContradiction qq247) :); have qq254 := (@Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge _ _ _ qq253 qq248 :);
     have qq260 := (@Cash.Proof.hadd _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq221 qq254 qq259 :); have qq553 := (fun (qq50 : ℂ) (qq51 : ‖qq50‖ = rexp qq28) => have qq52 := (@congrArg _ Prop _ _
     (fun _a => ‖_a‖ ≤ rexp (t * (‖y‖ ^ 2 + rexp (-g)) / 2 - (-G t (2 * g) p + G t g q) + Nat.cast q * qq28)) (atom.eq_1 t y p qq50) :); have qq53 := (@norm_mul _ _ _ qq34 ((y + qq50) ^ p) (Complex.exp (-(Complex.ofReal t * (DFunLike.coe
     (starRingEnd ℂ) y * qq50)))) :); have qq54 := (@congrArg _ Prop _ _ (fun _a => _a ≤ rexp (t * (‖y‖ ^ 2 + rexp (-g)) / 2 - (-G t (2 * g) p + G t g q) + Nat.cast q * qq28)) qq53 :); have qq56 := (@congrArg _ Prop _ _ (fun _a =>
     _a * ‖Complex.exp (-(Complex.ofReal t * (DFunLike.coe (starRingEnd ℂ) y * qq50)))‖ ≤ rexp (t * (‖y‖ ^ 2 + rexp (-g)) / 2 - (-G t (2 * g) p + G t g q) + Nat.cast q * qq28)) (@norm_pow _ _ qq55 qq34 (y + qq50) p) :);
     have qq57 := (Complex.norm_exp (-(Complex.ofReal t * (DFunLike.coe (starRingEnd ℂ) y * qq50))) :); have qq58 := (@congrArg _ Prop _ _ (fun _a => ‖y + qq50‖ ^ p * _a ≤ rexp (t * (‖y‖ ^ 2 + rexp (-g)) / 2 - (-G t
     (2 * g) p + G t g q) + Nat.cast q * qq28)) qq57 :); have qq59 := (Complex.neg_re (Complex.ofReal t * (DFunLike.coe (starRingEnd ℂ) y * qq50)) :); have qq60 := (@congrArg _ Prop _ _ (fun _a => ‖y + qq50‖ ^ p * rexp _a ≤ rexp
     (t * (‖y‖ ^ 2 + rexp (-g)) / 2 - (-G t (2 * g) p + G t g q) + Nat.cast q * qq28)) qq59 :); have qq61 := (Complex.re_ofReal_mul t (DFunLike.coe (starRingEnd ℂ) y * qq50) :); have qq62 := (@congrArg _ Prop _ _ (fun _a =>
     ‖y + qq50‖ ^ p * rexp (-_a) ≤ rexp (t * (‖y‖ ^ 2 + rexp (-g)) / 2 - (-G t (2 * g) p + G t g q) + Nat.cast q * qq28)) qq61 :); have qq82 := (@norm_nonneg ℂ SeminormedAddCommGroup.toSeminormedAddGroup (y + qq50) :);
     have qq83 := (@congrArg _ Prop _ _ (fun _a => ‖y + qq50‖ ≤ rexp _a) (@two_mul ℝ semiring.toNonAssocSemiring g) :); have qq84 := (@congrArg _ Prop _ _ (fun _a => ‖y + qq50‖ ≤ _a) (exp_add g g) :);
     have qq86 := (@norm_add_le ℂ SeminormedAddCommGroup.toSeminormedAddGroup y qq50 :); have qq88 := (@Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖qq50‖ :); have qq89 := (@Cash.Proof.aj ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖qq50‖ 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have qq90 := (@Cash.Proof.normAdd _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq87 qq88 qq89 :);
     have qq91 := (@Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖y + qq50‖) :); have qq92 := (@Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
     (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖y + qq50‖) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :);
     have qq93 := (@Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ qq91 qq92 :); have qq94 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
     (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖y + qq50‖) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have qq95 := (@Cash.Proof.aj ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖y + qq50‖) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖qq50‖ 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have qq96 := (@Cash.Proof.left0 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq94 qq95 :);
     have qq97 := (@Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq90 qq93 qq96 :); have qq98 := (@Cash.Proof.certify _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge _ _ _ qq97 qq86 :); have qq212 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖y + qq50‖) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have qq213 := (@Cash.Proof.normSub _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq91 qq211 qq212 :); have qq261 := (@Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖y + qq50‖) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have qq262 := (@Cash.Proof.aj ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖y + qq50‖) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨3, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have qq263 := (@Cash.Proof.right0 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq261 qq262 :);
     have qq266 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 8, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖y + qq50‖) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have qq267 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 8, 0⟩) (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 8, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖y + qq50‖) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))) :); have qq268 := (@Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ qq265 qq266 qq267 :);
     have qq272 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 8, 0⟩) (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 8, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖y + qq50‖) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))))) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨11, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have qq273 := (@Cash.Proof.both _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ qq268 qq271 qq272 :); have qq279 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 19, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖y + qq50‖) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have qq280 := (@Cash.Proof.right0 _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq278 qq279 :); have qq281 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨190, 0, 0⟩) (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 19, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖y + qq50‖) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))) :); have qq282 := (@Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ qq277 qq280 qq281 :);
     have qq287 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨190, 0, 0⟩) (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 19, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖y + qq50‖) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))))) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))) :); have qq288 := (@Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ qq282 qq286 qq287 :);
     have qq302 := (@Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖qq50‖ 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have qq303 := (@Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ qq88 qq302 :);
     have qq304 := (@Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖qq50‖ 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have qq305 := (@Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq249 qq303 qq304 :);
     have qq306 := (@Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.eq _ _ _ qq305 qq51 :); have qq313 := (@Cash.Proof.aj ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 190, 0⟩) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨19, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖qq50‖ 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have qq314 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge _ _ _ _ qq312 qq306 qq313 :); have qq318 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
     (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖qq50‖ 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have qq319 := (@Cash.Proof.aj ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖qq50‖ 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))) :); have qq320 := (@Cash.Proof.left1 _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq318 qq319 :); have qq321 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 190, 0⟩) (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨19, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) g 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp g) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖qq50‖ 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))))) :); have qq322 := (@Cash.Proof.both _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ qq317 qq320 qq321 :); have qq323 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq301 qq314 qq322 :); have qq329 := (@Cash.Proof.azr ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖y + qq50‖) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have qq330 := (@Cash.Proof.left1 _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq328 qq329 :); have qq331 := (@Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖y + qq50‖) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have qq332 := (@Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ qq327 qq330 qq331 :);
     have qq333 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖y + qq50‖) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have qq334 := (@Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ qq326 qq332 qq333 :);
     have qq336 := (@Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖qq50‖ 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have qq339 := (@Cash.Proof.azr ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖qq50‖ 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have qq340 := (@Cash.Proof.right1 _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq338 qq339 :); have qq341 := (@Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ qq337 qq340 qq336 :);
     have qq342 := (@Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ qq335 qq341 qq336 :); have qq343 := (@Cash.Proof.aj ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖y + qq50‖) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖qq50‖ 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have qq344 := (@Cash.Proof.both _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ qq334 qq342 qq343 :);
     have qq346 := (@Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (‖y + qq50‖) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl :); have qq347 := (@Cash.Proof.both _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ qq217 qq346 qq23 :); have qq348 := (@Cash.Proof.both _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ _ qq347 qq302 qq23 :); have qq351 := (fun (qq85 : ¬‖y + qq50‖ ≤ rexp g * rexp g) => have qq214 := (@Cash.Proof.certify _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt _ _ _ qq213 (Cash.Proof.negLE _ _ _ qq85) :); have qq264 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ Cash.Proof.Kind.ge _ _ _ qq214 qq260 qq263 :); have qq274 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq206 qq264 qq273 :); have qq289 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq197 qq274 qq288 :); have qq345 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq289 qq323 qq344 :); have qq349 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ Cash.Proof.Kind.gt _ _ _ qq98 qq345 qq348 :); (@Cash.Proof.hfalse _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) qq349 :) :);
     have qq352 := (Eq.mpr (id qq84) (Classical.byContradiction qq351) :); have qq353 := (pow_bound ht (Classical.byContradiction qq81) p qq82 (Eq.mpr (id qq83) qq352) :); have qq354 := (exp_pos (-(t * (DFunLike.coe
     (starRingEnd ℂ) y * qq50).re)) :); have qq355 := (@mul_le_mul_of_nonneg_right _ _ _ _ _ _ _ qq63 qq353 (LT.lt.le qq354) :); have qq356 := (@add_comm ℂ Complex.instAddCommMonoid.toAddCommSemigroup.toAddCommMagma y qq50 :);
     have qq357 := (@congrArg _ Prop _ _ (fun _a => ‖_a‖ ^ 2 = ‖qq50‖ ^ 2 + ‖y‖ ^ 2 + 2 * (DFunLike.coe (starRingEnd ℂ) y * qq50).re) qq356 :); have qq358 := (@congrArg _ Prop _ _ (fun _a => _a = ‖qq50‖ ^ 2 + ‖y‖ ^ 2 + 2 * (DFunLike.coe
     (starRingEnd ℂ) y * qq50).re) (Complex.sq_norm (qq50 + y)) :); have qq359 := (@congrArg _ Prop _ _ (fun _a => DFunLike.coe Complex.normSq (qq50 + y) = _a + ‖y‖ ^ 2 + 2 * (DFunLike.coe (starRingEnd ℂ) y * qq50).re)
     (Complex.sq_norm qq50) :); have qq360 := (@congrArg _ Prop _ _ (fun _a => DFunLike.coe Complex.normSq (qq50 + y) = DFunLike.coe Complex.normSq qq50 + _a + 2 * (DFunLike.coe (starRingEnd ℂ) y * qq50).re) (Complex.sq_norm y) :);
     have qq361 := (@congrArg _ Prop _ _ (fun _a => _a = DFunLike.coe Complex.normSq qq50 + DFunLike.coe Complex.normSq y + 2 * (DFunLike.coe (starRingEnd ℂ) y * qq50).re) (Complex.normSq_add qq50 y) :);
     have qq362 := (@mul_comm ℂ Complex.instNonUnitalCommRing.toNonUnitalNonAssocCommRing.toNonUnitalNonAssocCommSemiring.toCommMagma qq50 (DFunLike.coe (starRingEnd ℂ) y) :); have qq363 := (@congrArg _ Prop _ _ (fun _a =>
     DFunLike.coe Complex.normSq qq50 + DFunLike.coe Complex.normSq y + 2 * _a.re = DFunLike.coe Complex.normSq qq50 + DFunLike.coe Complex.normSq y + 2 * (DFunLike.coe (starRingEnd ℂ) y * qq50).re) qq362 :); have qq364 := (Eq.mpr
     (id qq360) (Eq.mpr (id qq361) (Eq.mpr (id qq363) rfl)) :); have qq365 := (Eq.mpr (id qq357) (Eq.mpr (id qq358) (Eq.mpr (id qq359) qq364)) :); have qq366 := (@congrArg _ Prop _ _ (fun _a => rexp (G t (2 * g) p + t * (_a + rexp
     (-(2 * g))) / 2) * rexp (-(t * (DFunLike.coe (starRingEnd ℂ) y * qq50).re)) ≤ rexp (t * (‖y‖ ^ 2 + rexp (-g)) / 2 - (-G t (2 * g) p + G t g q) + Nat.cast q * qq28)) qq365 :); have qq367 := (@congrArg _ Prop _ _ (fun _a => rexp (G t
     (2 * g) p + t * (_a ^ 2 + ‖y‖ ^ 2 + 2 * (DFunLike.coe (starRingEnd ℂ) y * qq50).re + rexp (-(2 * g))) / 2) * rexp (-(t * (DFunLike.coe (starRingEnd ℂ) y * qq50).re)) ≤ rexp (t * (‖y‖ ^ 2 + rexp (-g)) / 2 - (-G t
     (2 * g) p + G t g q) + Nat.cast q * qq28)) qq51 :); have qq368 := (exp_add (G t (2 * g) p + t * (rexp qq28 ^ 2 + ‖y‖ ^ 2 + 2 * (DFunLike.coe (starRingEnd ℂ) y * qq50).re + rexp (-(2 * g))) / 2) (-(t * (DFunLike.coe
     (starRingEnd ℂ) y * qq50).re)) :); have qq369 := (@congrArg _ Prop _ _ (fun _a => _a ≤ rexp (t * (‖y‖ ^ 2 + rexp (-g)) / 2 - (-G t (2 * g) p + G t g q) + Nat.cast q * qq28)) (Eq.symm qq368) :); have qq370 := (@exp_le_exp (G t
     (2 * g) p + t * (rexp qq28 ^ 2 + ‖y‖ ^ 2 + 2 * (DFunLike.coe (starRingEnd ℂ) y * qq50).re + rexp (-(2 * g))) / 2 + -(t * (DFunLike.coe (starRingEnd ℂ) y * qq50).re)) (t * (‖y‖ ^ 2 + rexp (-g)) / 2 - (-G t
     (2 * g) p + G t g q) + Nat.cast q * qq28) :); have qq371 := (@congrArg _ Prop _ _ (fun _a => _a) (propext qq370) :); have qq372 := (@congrArg _ Prop _ _ (fun _a => G t (2 * g) p + t * (rexp qq28 ^ 2 + ‖y‖ ^ 2 + 2 * (DFunLike.coe
     (starRingEnd ℂ) y * qq50).re + rexp (-(2 * g))) / 2 + -(t * (DFunLike.coe (starRingEnd ℂ) y * qq50).re) ≤ t * (‖y‖ ^ 2 + rexp (-g)) / 2 - (-G t (2 * g) p + _a) + Nat.cast q * qq28) qq32 :); have qq417 := (@Cash.Proof.normAtom ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((DFunLike.coe (starRingEnd ℂ) y * qq50).re) :); have qq418 := (@Cash.Proof.epsL ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
     (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((DFunLike.coe (starRingEnd ℂ) y * qq50).re) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) :);
     have qq419 := (@Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq418 (@Eq.refl Bool true) :); have qq420 := (@Cash.Proof.normMul _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq65 qq417 qq419 :); have qq421 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨2, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((DFunLike.coe (starRingEnd ℂ) y * qq50).re) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :);
     have qq422 := (@Cash.Proof.normAdd _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq416 qq420 qq421 :); have qq423 := (@Cash.Proof.aj ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨2, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((DFunLike.coe (starRingEnd ℂ) y * qq50).re) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-(2 * g))) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have qq424 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨2, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((DFunLike.coe (starRingEnd ℂ) y * qq50).re) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-(2 * g))) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have qq425 := (@Cash.Proof.left1 _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq423 qq424 :); have qq426 := (@Cash.Proof.normAdd _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq422 qq390 qq425 :);
     have qq435 := (@Cash.Proof.preL _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t _ _ _ 1 qq418 :); have qq436 := (@Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _
     (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) qq435 (@Eq.refl Bool true) :); have qq438 := (@Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨2, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((DFunLike.coe (starRingEnd ℂ) y * qq50).re) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-(2 * g))) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have qq439 := (@Cash.Proof.mulR _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ qq436 qq437 qq438 :); have qq440 := (@Cash.Proof.ajs ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-(2 * g))) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨2, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((DFunLike.coe (starRingEnd ℂ) y * qq50).re) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))) :);
     have qq441 := (@Cash.Proof.mulR _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ qq434 qq439 qq440 :); have qq442 := (@Cash.Proof.normMul _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq374 qq426 qq441 :); have qq447 := (@Cash.Proof.epsR ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((DFunLike.coe (starRingEnd ℂ) y * qq50).re) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) :); have qq448 := (@Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq447
     (@Eq.refl Bool true) :); have qq449 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 1⟩)
     (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-(2 * g))) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((DFunLike.coe (starRingEnd ℂ) y * qq50).re) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) :); have qq450 := (@Cash.Proof.mulL _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ qq446 qq448 qq449 :);
     have qq457 := (@Cash.Proof.aj ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 1⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-(2 * g))) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((DFunLike.coe (starRingEnd ℂ) y * qq50).re) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 1⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 1⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))) :); have qq458 := (@Cash.Proof.mulL _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ _ qq450 qq456 qq457 :);
     have qq459 := (@Cash.Proof.normMul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq442 qq444 qq458 :); have qq460 := (@Cash.Rules.div_rule ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (t * (rexp qq28 ^ 2 + ‖y‖ ^ 2 + 2 * (DFunLike.coe (starRingEnd ℂ) y * qq50).re + rexp (-(2 * g)))) 2 :); have qq464 := (@Cash.Proof.aj ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 1⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-(2 * g))) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((DFunLike.coe (starRingEnd ℂ) y * qq50).re) 1 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))) (@Cash.Proof.node ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 1⟩) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp qq28) 2 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.node ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 1⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ‖y‖ 2 (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))) (@Cash.Proof.leaf ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (G t (2 * g) p) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))) :); have qq465 := (@Cash.Proof.right1 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq463 qq464 :);
     have qq466 := (@Cash.Proof.normAdd _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq405 (Eq.trans qq460 qq459) qq465 :); have qq467 := (@Cash.Proof.mLeaf _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq435 rfl :); have qq468 := (@Cash.Proof.normMul _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq374 qq417 qq467 :); have qq469 := (@Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) t 1 (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) ((DFunLike.coe (starRingEnd ℂ) y * qq50).re) 1 (@Cash.Proof.eps ℝ
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have qq470 := (@Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ qq468 qq469 :);
     have qq472 := (@Cash.Proof.left1 _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq469 qq471 :); have qq474 := (@Cash.Proof.left0 _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq472 qq473 :); have qq475 := (@Cash.Proof.normAdd _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq466 qq470 qq474 :);
     have qq535 := (@Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq475 qq527 qq534 :); have qq548 := (fun (qq373 : ¬G t (2 * g) p + t * (rexp qq28 ^ 2 + ‖y‖ ^ 2 + 2 * (DFunLike.coe
     (starRingEnd ℂ) y * qq50).re + rexp (-(2 * g))) / 2 + -(t * (DFunLike.coe (starRingEnd ℂ) y * qq50).re) ≤ t * (‖y‖ ^ 2 + rexp (-g)) / 2 - (-G t (2 * g) p + (Nat.cast q * qq28 - t * (rexp qq28 ^ 2 / 2))) + Nat.cast q * qq28) =>
     have qq536 := (@Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt _ _ _ qq535 (@Cash.Proof.negLE ℝ _ _ _ qq373) :); have qq542 := (@Cash.Proof.hmul _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq536 qq537 qq541 :); have qq546 := (@Cash.Proof.hadd _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq404 qq542 qq545 :); (@Cash.Proof.hfalse _
     ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) qq546 :) :); have qq549 := (Eq.mpr (id qq372) (Classical.byContradiction qq548) :); have qq550 := (Eq.mpr (id qq367) (Eq.mpr (id qq369) (Eq.mpr (id qq371) qq549)) :);
     have qq551 := (Eq.mpr (id qq62) (LE.le.trans qq355 (Eq.mpr (id qq366) qq550)) :); have qq552 := (Eq.mpr (id qq56) (Eq.mpr (id qq58) (Eq.mpr (id qq60) qq551)) :); (Eq.mpr (id qq52) (Eq.mpr (id qq54) qq552) :) :); have qq554 := (T_bound
     (@id (Differentiable ℂ (atom t y p)) qq49) _ _ _ qq553 :); have qq555 := (Eq.mpr (id qq38) (Eq.mpr (id qq42) (Eq.mpr (id qq44) qq554)) :); (Eq.mpr (id qq33) (Eq.mpr (id qq36) qq555) :) :);
     (@And.casesOn _ _ (fun x => ‖core t g y p q‖ ≤ rexp (t * (‖y‖ ^ 2 + rexp (-g)) / 2)) qq29 qq556 :)
   exact @Exists.casesOn _ _ (fun x => ‖core t g y p q‖ ≤ rexp (t * (‖y‖ ^ 2 + rexp (-g)) / 2)) (G_support ht (Classical.byContradiction qq27) q) qq558)

set_option maxHeartbeats 4000000 in
lemma right_bound (ht : 0 < t) (hg : 10 ≤ g) (r : ℝ)
    {y : ℂ} (hy : ‖y‖ ≤ 2 * exp g) {q k : ℕ} (hq : q ≤ k) :
    ‖right t g r y k q‖ ≤ exp (3*g*(k-q : ℝ) +
      (-r*k - G t g k + t * (2*exp (-g)))) := by
  (set_option backward.isDefEq.respectTransparency false in
   have qq1 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let qq3 := rexp (-g)
   let qq4 := 3 * g * (Nat.cast k - Nat.cast q) + (-r * Nat.cast k - G t g k + t * (2 * qq3))
   have qq5 := @congrArg _ Prop _ _ (fun _a => ‖_a‖ ≤ rexp qq4) (right.eq_1 t g r y k q)
   have qq6 := @NormedDivisionRing.toNormMulClass ℂ NormedField.toNormedDivisionRing
   let qq7 := -r * Nat.cast k - G t g q
   have qq8 := @norm_mul _ _ _ qq6 (Complex.ofReal (rexp qq7)) (T (tail t y) (k - q))
   have qq9 := @congrArg _ Prop _ _ (fun _a => _a ≤ rexp qq4) qq8
   have qq10 := Complex.norm_of_nonneg (@LT.lt.le ℝ _ 0 (rexp qq7) (exp_pos qq7))
   have qq11 := @congrArg _ Prop _ _ (fun _a => _a * ‖T (tail t y) (k - q)‖ ≤ rexp qq4) qq10
   have qq12 := @IsStrictOrderedRing.toPosMulStrictMono _ _ _ instIsStrictOrderedRing
   have qq13 := @PosMulReflectLE.toPosMulReflectLT _ _ _ (@PosMulStrictMono.toPosMulReflectLE _ _ _ _ qq12)
   have qq14 := @le_div_iff₀' _ _ _ qq13 (‖T (tail t y) (k - q)‖) (rexp qq4) _ (exp_pos qq7)
   have qq15 := @congrArg _ Prop _ _ (fun _a => _a) (Eq.symm (propext qq14))
   let qq16 := qq4 - qq7
   have qq17 := @Eq.symm ℝ (rexp qq16) (rexp qq4 / rexp qq7) (exp_sub qq4 qq7)
   have qq18 := @congrArg _ Prop _ _ (fun _a => ‖T (tail t y) (k - q)‖ ≤ _a) qq17
   have qq19 := @differentiable_id ℂ DenselyNormedField.toNontriviallyNormedField ℂ Complex.instNormedAddCommGroup.toAddCommGroup RCLike.innerProductSpace.toModule PseudoMetricSpace.toUniformSpace.toTopologicalSpace
   have qq20 := @Differentiable.const_mul _ _ _ _ _ _ _ _ (fun y => y) qq19 (DFunLike.coe (starRingEnd ℂ) y)
   have qq21 := Differentiable.cexp (Differentiable.const_mul qq20 (Complex.ofReal t))
   have qq32 := @Nat.cast_sub ℝ instRing.toAddGroupWithOne _ _ hq
   let qq35 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let qq36 := G t g q - G t g k
   let qq37 := Cash.Proof.pre (G t g k) 1 Cash.Proof.eps
   have qq38 := @Cash.Proof.cLeaf ℝ qq35 qq37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq35 (G t g k)) qq38
   let qq40 := Cash.Proof.pre (G t g q) 1 Cash.Proof.eps
   let qq41 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq40
   let qq42 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq37
   have qq43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq35 (G t g q)) qq39 (@Cash.Proof.aj ℝ qq35 qq41 qq42)
   have qq44 := @Cash.Proof.cLeaf ℝ qq35 qq40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq45 := @Cash.Proof.cLeaf ℝ qq35 qq37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq46 := Cash.Proof.both _ _ _ _ _ _ _ qq44 qq45 (@Cash.Proof.azl ℝ qq35 Cash.Proof.z)
   have qq47 := @Cash.Proof.cLeaf ℝ qq35 qq40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq48 := Cash.Proof.both _ _ _ _ _ _ _ qq47 qq38 (@Cash.Proof.azl ℝ qq35 Cash.Proof.z)
   have qq49 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ qq43 qq46) qq48
   have qq50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq35 (|qq36|)) qq49 (@Cash.Proof.aj ℝ _ _ _)
   have qq51 := And.right (And.right (@Cash.Rules.abs_rule ℝ qq35 qq36))
   have qq52 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq50 (And.left qq51)
   have qq53 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq35) (@Cash.Proof.azl ℝ qq35 Cash.Proof.z)
   have qq54 := @Cash.Proof.azr ℝ qq35 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
   have qq55 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq35 t) qq53 qq54
   have qq56 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq55 ht
   let qq57 := Cash.Proof.pre qq3 1 Cash.Proof.eps
   have qq58 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq35 qq57) rfl
   have qq59 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq35 2) (@Cash.Proof.normAtom ℝ qq35 qq3) qq58
   have qq68 := @congrArg _ Prop _ _ (fun _a => ‖y‖ * _a ≤ 2 * qq3) (exp_sub (-g) g)
   let qq71 := Cash.Proof.pre (rexp g) 1 Cash.Proof.eps
   have qq72 := @Cash.Proof.cLeaf ℝ qq35 qq71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq73 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq35 (rexp g)) qq72
   let qq74 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq71
   have qq75 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq35) qq73 (@Cash.Proof.azl ℝ qq35 qq74)
   have qq77 := fun (qq70 : rexp g = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq75 qq70
   let qq79 := Cash.Proof.pre (rexp g)⁻¹ 1 Cash.Proof.eps
   have qq80 := Cash.Proof.preL (rexp g) _ _ _ 1 (@Cash.Proof.epsL ℝ qq35 qq79)
   have qq81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq80 rfl
   have qq82 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq35 (rexp g)) (@Cash.Proof.normAtom ℝ qq35 ((rexp g)⁻¹)) qq81
   let qq83 := Cash.Proof.pre (rexp g) 1 qq79
   have qq84 := @Cash.Proof.cLeaf ℝ qq35 qq83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq85 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq35) (Cash.Proof.normNeg _ _ _ qq82 qq84) (@Cash.Proof.aj ℝ _ _ _)
   have qq87 := fun (qq78 : rexp g * (rexp g)⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq85 qq78
   have qq88 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq35 (rexp g)))
   have qq90 := @Cash.Proof.azr ℝ qq35 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq71)
   have qq91 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq35 (rexp g)) qq53 qq90
   have qq92 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq91 (exp_pos g)
   have qq93 := @Cash.Proof.cLeaf ℝ qq35 qq71 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq95 := fun (qq89 : Cash.Proof.Holds Cash.Proof.Kind.eq qq74) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq89 qq92 qq93)
   have qq96 := Or.resolve_left (Or.imp qq77 qq87 (And.right (And.right qq88))) qq95
   have qq97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq35 qq57) rfl
   have qq98 := @Cash.Proof.preR ℝ _ qq3 qq83 Cash.Proof.eps qq83 1 (@Cash.Proof.epsR ℝ qq35 qq83)
   have qq99 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq98 (@Eq.refl Bool true)
   let qq100 := Cash.Proof.pre qq3 1 qq83
   have qq101 := @Cash.Proof.ajs ℝ qq35 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq57) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq100)
   have qq102 := Cash.Proof.heqMul _ _ _ qq96 (Cash.Proof.mulL _ _ _ _ _ _ qq97 qq99 qq101)
   have qq103 := Cash.Proof.preL qq3 _ _ _ 1 (@Cash.Proof.epsL ℝ qq35 qq79)
   have qq104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq103 rfl
   have qq105 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq35 qq3) (@Cash.Proof.normAtom ℝ qq35 ((rexp g)⁻¹)) qq104
   have qq106 := Eq.trans (@Cash.Rules.div_rule ℝ qq35 qq3 (rexp g)) qq105
   have qq107 := Cash.Proof.preL ‖y‖ _ _ _ 1 (@Cash.Proof.epsL ℝ qq35 qq79)
   have qq108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR qq3 _ _ _ 1 qq107) (@Eq.refl Bool true)
   have qq109 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq35 ‖y‖) qq106 qq108
   have qq110 := @Cash.Proof.cLeaf ℝ qq35 qq57 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   let qq111 := Cash.Proof.pre qq3 1 (Cash.Proof.pre ‖y‖ 1 qq79)
   have qq112 := @Cash.Proof.aj ℝ qq35 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq111) (Cash.Proof.leaf ⟨0, 2, 0⟩ qq57)
   have qq113 := Cash.Proof.normSub _ _ _ _ _ qq109 (Cash.Proof.normNeg _ _ _ qq59 qq110) qq112
   have qq115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq35 qq111) (@Eq.refl Bool true)
   have qq116 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq35 qq57) rfl
   have qq117 := @Cash.Proof.aj ℝ qq35 (Cash.Proof.leaf ⟨1, 0, 1⟩ qq111) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq57)
   have qq119 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq35 qq71) rfl
   have qq120 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq35 2) (@Cash.Proof.normAtom ℝ qq35 (rexp g)) qq119
   let qq121 := Cash.Proof.pre ‖y‖ 1 Cash.Proof.eps
   have qq122 := @Cash.Proof.cLeaf ℝ qq35 qq121 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq123 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq35 ‖y‖) qq122
   have qq124 := @Cash.Proof.aj ℝ qq35 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq71) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq121)
   have qq125 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq120 qq123 qq124) hy
   have qq126 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq35 qq71) rfl
   have qq127 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq35 qq121) rfl
   have qq128 := @Cash.Proof.aj ℝ qq35 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq71) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq121)
   have qq129 := Cash.Proof.hmul _ _ _ _ _ qq125 (@Cash.Proof.hpos ℝ qq35 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq126 qq127 qq128)
   have qq132 := fun (qq130 : 0 < (rexp g)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq35 ((rexp g)⁻¹)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ qq35)
     (@Cash.Proof.azl ℝ qq35 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) qq130
   have qq135 := fun (qq133 : rexp g ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq75 qq133
   have qq138 := fun (qq136 : Cash.Proof.Holds Cash.Proof.Kind.ge qq74) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq136 qq92 qq93)
   have qq139 := Or.resolve_right (Or.imp qq132 qq135 (And.left qq88)) qq138
   have qq140 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ qq3 _ _ _ _ (@Cash.Proof.normAtom ℝ qq35 qq3) qq53 (@Cash.Proof.azr ℝ _ _)) (exp_pos (-g))
   have qq141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR qq3 _ _ _ 1 qq80) rfl
   have qq142 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (Cash.Proof.preR qq3 _ _ _ 1 qq107) rfl
   have qq143 := @Cash.Proof.ajs ℝ qq35 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq100) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq111)
   have qq144 := Cash.Proof.hmul Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq129 (Cash.Proof.hmul _ _ _ _ _ qq140 qq139 qq104) (Cash.Proof.mulL _ _ _ _ _ _ qq141 qq142 qq143)
   have qq147 := fun (qq69 : ¬‖y‖ * (qq3 / rexp g) ≤ 2 * qq3) => have qq114 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq113 (@Cash.Proof.negLE ℝ _ _ _ qq69) :); have qq118 := (Cash.Proof.hmul _ _ _ _ _ qq114 (@Cash.Proof.hpos ℝ qq35
     (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq115 qq116 qq117) :); have qq145 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq118 qq144 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _
     (@Cash.Proof.cLeaf ℝ _ qq111 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have qq146 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq102 qq145 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@Cash.Proof.cLeaf ℝ _ qq100 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ qq57 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq35 Cash.Proof.z)) :); (Cash.Proof.hfalse qq146 :)
   have qq148 := Eq.mpr (id qq68) (Classical.byContradiction qq147)
   have qq151 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ qq35 qq57)
   have qq152 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) qq151 rfl
   let qq156 := Cash.Proof.pre t 1 qq57
   let qq157 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq156
   let qq160 := Cash.Proof.pre g 1 Cash.Proof.eps
   have qq161 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ qq35 qq160) rfl
   have qq162 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq35 3) (@Cash.Proof.normAtom ℝ qq35 g) qq161
   let qq163 : ℝ := Cash.Proof.pre (Nat.cast q) 1 Cash.Proof.eps
   have qq164 := Cash.Proof.preL g _ _ _ 1 (@Cash.Proof.epsL ℝ qq35 qq163)
   have qq165 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 3, 0⟩) qq164 rfl
   let qq166 : ℝ := Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps
   have qq167 := Cash.Proof.preL g _ _ _ 1 (@Cash.Proof.epsL ℝ qq35 qq166)
   have qq168 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) qq167 rfl
   have qq169 := Cash.Proof.mulR _ _ _ _ _ _ qq165 qq168 (@Cash.Proof.ajs ℝ _ _ _)
   have qq170 := @Cash.Proof.cLeaf ℝ qq35 qq163 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq171 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq35 (Nat.cast q)) qq170
   have qq172 := @Cash.Proof.ajs ℝ qq35 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq166) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq163)
   have qq173 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq35 (Nat.cast k)) qq171 qq172
   have qq174 := @Cash.Proof.cLeaf ℝ qq35 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq175 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq35 r) qq174
   have qq176 := @Cash.Proof.epsR ℝ qq35 (Cash.Proof.pre r 1 Cash.Proof.eps)
   have qq177 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (Nat.cast k) _ _ _ 1 qq176) rfl
   have qq178 := Cash.Proof.normMul _ _ _ _ _ qq175 (@Cash.Proof.normAtom ℝ qq35 (Nat.cast k)) qq177
   have qq179 := Cash.Proof.normSub _ _ _ _ _ qq178 qq39 (@Cash.Proof.aj ℝ _ _ qq42)
   have qq180 := Cash.Proof.normAdd _ _ _ _ _ qq179 (@Cash.Proof.normMul ℝ _ t _ _ _ qq157 (@Cash.Proof.normAtom ℝ qq35 t) qq59 qq152) (@Cash.Proof.left0 ℝ _ _ qq42 qq157 _ _ (@Cash.Proof.ajs ℝ _ _ qq157) (@Cash.Proof.aj ℝ _ _ qq42))
   have qq181 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ qq162 qq173 qq169) qq180 (@Cash.Proof.both ℝ _ _ _ _ qq42 _ _ _ (@Cash.Proof.right1 ℝ _ qq157 _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ qq157 _))
     (@Cash.Proof.aj ℝ _ _ qq42) (@Cash.Proof.aj ℝ _ _ _))
   have qq182 := @Cash.Proof.cLeaf ℝ qq35 (Cash.Proof.pre (Nat.cast k) 1 (Cash.Proof.pre r 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq183 := Cash.Proof.pre g 1 qq166
   let qq184 := Cash.Proof.leaf ⟨3, 0, 0⟩ qq183
   have qq185 := Cash.Proof.left0 _ _ _ _ _ qq182 (@Cash.Proof.azl ℝ qq35 qq184)
   let qq186 := Cash.Proof.node qq157 qq41
   have qq187 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq35 qq157 qq41) qq185 (@Cash.Proof.aj ℝ qq35 qq186 qq184)
   let qq188 := Cash.Proof.pre g 1 qq163
   have qq189 := @Cash.Proof.aj ℝ qq35 (Cash.Proof.node qq186 qq184) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 3, 0⟩ qq188) qq42)
   have qq190 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ qq178 (@Cash.Proof.normNeg ℝ _ _ qq41 _ (@Cash.Proof.normAtom ℝ qq35 (G t g q)) qq44) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.both ℝ _ _ _ qq41 _ _ _ _ qq47 qq182
     (@Cash.Proof.azl ℝ qq35 Cash.Proof.z))
   have qq191 := Cash.Proof.normSub _ _ _ _ _ qq181 qq190 (Cash.Proof.left0 _ _ _ _ _ qq187 qq189)
   have qq192 := @Cash.Proof.cLeaf ℝ qq35 qq160 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq193 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq35 g) qq192
   have qq194 := @Cash.Proof.aLeaf ℝ qq35 qq160 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq195 := Cash.Proof.preR g _ _ _ 1 (@Cash.Proof.epsR ℝ qq35 qq163)
   have qq196 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) qq195 rfl
   have qq197 := Cash.Proof.preR g _ _ _ 1 (@Cash.Proof.epsR ℝ qq35 qq166)
   have qq198 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) qq197 rfl
   have qq199 := Cash.Proof.mulL _ _ _ _ _ _ qq196 qq198 (@Cash.Proof.ajs ℝ _ _ _)
   have qq200 := Cash.Proof.normMul _ _ _ _ _ qq173 (Cash.Proof.normSub _ _ _ _ _ qq193 qq193 qq194) qq199
   have qq201 := @Cash.Proof.aLeaf ℝ qq35 qq183 (⟨3, 0, 0⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq202 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq183
   have qq203 := Cash.Proof.left1 _ _ _ _ _ qq201 (@Cash.Proof.aj ℝ qq35 qq186 qq202)
   have qq204 := @Cash.Proof.aLeaf ℝ qq35 qq188 (⟨0, 3, 0⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq205 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq188
   have qq206 := Cash.Proof.left0 _ _ _ _ _ qq204 (@Cash.Proof.aj ℝ qq35 qq205 qq42)
   have qq207 := @Cash.Proof.aj ℝ qq35 (Cash.Proof.node qq186 qq202) (Cash.Proof.node qq205 qq42)
   have qq208 := Cash.Proof.normAdd _ _ _ _ _ qq191 qq200 (Cash.Proof.both _ _ _ _ _ _ _ qq203 qq206 qq207)
   have qq209 := @Cash.Proof.cLeaf ℝ qq35 qq183 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq210 := @Cash.Proof.cLeaf ℝ qq35 qq156 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq211 := Cash.Proof.both _ _ _ _ _ _ _ qq210 qq44 (@Cash.Proof.azl ℝ qq35 Cash.Proof.z)
   have qq212 := Cash.Proof.both _ _ _ _ _ _ _ qq211 qq209 (@Cash.Proof.azl ℝ qq35 Cash.Proof.z)
   have qq213 := @Cash.Proof.cLeaf ℝ qq35 qq188 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq214 := Cash.Proof.both _ _ _ _ _ _ _ qq213 qq45 (@Cash.Proof.azl ℝ qq35 Cash.Proof.z)
   have qq215 := Cash.Proof.both _ _ _ _ _ _ _ qq212 qq214 (@Cash.Proof.azl ℝ qq35 Cash.Proof.z)
   let qq219 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq37
   let qq220 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq188
   let qq223 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq40
   let qq224 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq183
   have qq228 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq156) qq223 qq157 Cash.Proof.z qq223 qq210 (@Cash.Proof.azl ℝ qq35 qq223)
   have qq229 := Cash.Proof.right0 _ _ _ _ _ qq228 (@Cash.Proof.aj ℝ qq35 qq223 qq224)
   have qq233 := @Cash.Proof.aj ℝ qq35 (Cash.Proof.node qq223 qq224) (Cash.Proof.node qq220 qq219)
   have qq235 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq164 rfl
   have qq236 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq167 rfl
   have qq237 := Cash.Proof.mulR _ _ _ _ _ _ qq235 qq236 (@Cash.Proof.ajs ℝ qq35 qq205 qq202)
   have qq238 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq35 g) qq173 qq237
   let qq239 := Cash.Proof.pre |qq36| 1 Cash.Proof.eps
   have qq240 := @Cash.Proof.cLeaf ℝ qq35 qq239 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq241 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq35 (|qq36|)) qq240
   let qq242 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq239
   have qq243 := @Cash.Proof.ajs ℝ qq35 (Cash.Proof.node qq202 qq205) qq242
   have qq245 := @Cash.Proof.cLeaf ℝ qq35 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have qq246 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq35 10) qq245
   have qq247 := @Cash.Proof.ajs ℝ qq35 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq160) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
   have qq248 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq35 g) qq246 qq247
   have qq249 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq248 hg
   have qq250 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ qq35 Cash.Proof.eps) rfl
   have qq251 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ qq35 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq35 (⟨10, 0, 0⟩) rfl) qq250
   have qq252 := @Cash.Proof.azl ℝ qq35 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq160)
   have qq253 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq35) qq193 qq252
   have qq255 := @Cash.Proof.aj ℝ qq35 (Cash.Proof.leaf ⟨10, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq160)
   have qq257 := @Cash.Proof.cLeaf ℝ qq35 Cash.Proof.eps (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
   have qq258 := Cash.Proof.both _ _ _ _ _ _ _ qq257 qq192 (@Cash.Proof.azl ℝ qq35 Cash.Proof.z)
   have qq260 := fun (qq244 : ¬0 ≤ g) => have qq254 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq253 (Cash.Proof.negLE _ _ _ qq244) :); have qq256 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq251 qq254 qq255 :);
     have qq259 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq249 qq256 qq258 :); (Cash.Proof.hfalse qq259 :)
   have qq261 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq238 qq241 qq243) (G_lip ht (Classical.byContradiction qq260) hq)
   have qq262 := @Cash.Proof.cLeaf ℝ qq35 qq183 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq263 := @Cash.Proof.left1 ℝ _ qq223 qq224 qq202 Cash.Proof.z qq223 qq262 (@Cash.Proof.azr ℝ qq35 qq223)
   have qq264 := @Cash.Proof.cLeaf ℝ qq35 qq188 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq265 := @Cash.Proof.left0 ℝ _ qq220 qq219 qq205 Cash.Proof.z qq219 qq264 (@Cash.Proof.azl ℝ qq35 qq219)
   have qq266 := @Cash.Proof.both ℝ _ (Cash.Proof.node qq223 qq224) (Cash.Proof.node qq220 qq219) qq202 qq205 qq223 qq219 (Cash.Proof.node qq223 qq219) qq263 qq265 (@Cash.Proof.aj ℝ qq35 qq223 qq219)
   have qq267 := @Cash.Proof.aj ℝ qq35 qq242 (Cash.Proof.node qq223 qq219)
   have qq273 := fun (qq22 : ℂ) (qq23 : ‖qq22‖ = rexp (-g - g)) => have qq24 := (@congrArg _ Prop _ _ (fun _a => ‖_a‖ ≤ rexp (qq16 + Nat.cast (k - q) * (-g - g))) (tail.eq_1 t y qq22) :); let qq25 := (DFunLike.coe
     (starRingEnd ℂ) y * qq22 :); have qq26 := (@congrArg _ Prop _ _ (fun _a => _a ≤ rexp (qq16 + Nat.cast (k - q) * (-g - g))) (Complex.norm_exp (Complex.ofReal t * qq25)) :); have qq27 := (@congrArg _ Prop _ _ (fun _a => rexp _a ≤ rexp
     (qq16 + Nat.cast (k - q) * (-g - g))) (Complex.re_ofReal_mul t qq25) :); let qq28 := (qq25.re :); let qq29 := (t * qq28 :); have qq30 := (@exp_le_exp qq29 (qq16 + Nat.cast (k - q) * (-g - g)) :); have qq31 := (@congrArg _ Prop _ _
     (fun _a => _a) (propext qq30) :); have qq33 := (@congrArg _ Prop _ _ (fun _a => qq29 ≤ qq16 + _a * (-g - g)) qq32 :); let qq60 := (Cash.Proof.pre qq28 1 Cash.Proof.eps :); have qq61 := (@Cash.Proof.cLeaf ℝ qq35 qq60 (⟨1, 0, 0⟩)
     (⟨0, 1, 0⟩) rfl :); have qq62 := (Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq35 qq28) qq61 :); have qq63 := (@Cash.Proof.ajs ℝ qq35 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq57) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq60) :);
     have qq64 := (@norm_mul _ _ _ qq6 (DFunLike.coe (starRingEnd ℂ) y) qq22 :); have qq65 := (@congrArg _ Prop _ _ (fun _a => _a ≤ 2 * qq3) qq64 :); have qq66 := (@congrArg _ Prop _ _ (fun _a => _a * ‖qq22‖ ≤ 2 * qq3)
     (Complex.norm_conj y) :); have qq67 := (@congrArg _ Prop _ _ (fun _a => ‖y‖ * _a ≤ 2 * qq3) qq23 :); have qq149 := (Eq.mpr (id qq65) (Eq.mpr (id qq66) (Eq.mpr (id qq67) qq148)) :);
     have qq150 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq59 qq62 qq63) (LE.le.trans (Complex.re_le_norm qq25) qq149) :); have qq153 := (@Cash.Proof.preL ℝ _ t Cash.Proof.eps qq60 qq60 1
     (@Cash.Proof.epsL ℝ qq35 qq60) :); have qq154 := (Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq153 (@Eq.refl Bool true) :); let qq155 := (Cash.Proof.pre t 1 qq60 :); have qq158 := (@Cash.Proof.ajs ℝ qq35
     (Cash.Proof.leaf ⟨0, 1, 0⟩ qq155) qq157 :); have qq159 := (Cash.Proof.hmul _ _ _ _ _ qq56 qq150 (Cash.Proof.mulR _ _ _ _ _ _ qq154 qq152 qq158) :); have qq216 := (Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq153 rfl :);
     let qq217 := (Cash.Proof.leaf ⟨1, 0, 0⟩ qq155 :); have qq218 := (@Cash.Proof.normMul ℝ _ t qq28 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq60) qq217 (@Cash.Proof.normAtom ℝ qq35 t)
     (@Cash.Proof.normAtom ℝ qq35 qq28) qq216 :); let qq221 := (Cash.Proof.node qq219 qq217 :); have qq222 := (Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq35 qq217 qq219) (@Cash.Proof.aj ℝ qq35 qq220 qq221) :);
     have qq225 := (@Cash.Proof.aj ℝ qq35 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ qq156) qq223) qq224) (Cash.Proof.node qq220 qq221) :); have qq226 := (Cash.Proof.normSub _ _ _ _ _ qq218
     (Cash.Proof.normNeg _ _ _ qq208 qq215) (Cash.Proof.right1 _ _ _ _ _ qq222 qq225) :); have qq230 := (@Cash.Proof.cLeaf ℝ qq35 qq155 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl :); have qq231 := (@Cash.Proof.right1 ℝ _ qq219 qq217 (Cash.Proof.leaf
     ⟨0, 1, 0⟩ qq155) Cash.Proof.z qq219 qq230 (@Cash.Proof.azr ℝ qq35 qq219) :); have qq232 := (Cash.Proof.right1 _ _ _ _ _ qq231 (@Cash.Proof.aj ℝ qq35 qq220 qq219) :); have qq270 := (fun
     (qq34 : ¬qq29 ≤ qq16 + (Nat.cast k - Nat.cast q) * (-g - g)) => have qq227 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq226 (@Cash.Proof.negLE ℝ _ qq29 _ qq34) :);
     have qq234 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq159 qq227 (Cash.Proof.both _ _ _ _ _ _ _ qq229 qq232 qq233) :); have qq268 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq234 qq261
     (Cash.Proof.right1 _ _ _ _ _ qq266 qq267) :); have qq269 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq52 qq268 (@Cash.Proof.both ℝ _ _ _ qq242 _ _ _ _ qq240 qq46 (@Cash.Proof.azl ℝ qq35 Cash.Proof.z)) :);
     (Cash.Proof.hfalse qq269 :) :); have qq271 := (Eq.mpr (id qq33) (Classical.byContradiction qq270) :); have qq272 := (Eq.mpr (id qq26) (Eq.mpr (id qq27) (Eq.mpr (id qq31) qq271)) :); (Eq.mpr (id qq24) qq272 :)
   have qq274 := T_bound (@id (Differentiable ℂ (tail t y)) qq21) _ _ _ qq273
   have qq275 := Eq.mpr (id qq11) (Eq.mpr (id qq15) (Eq.mpr (id qq18) qq274))
   exact Eq.mpr (id qq5) (Eq.mpr (id qq9) qq275))

lemma choose_bound (g : ℝ) {p j : ℕ} (hp : p ≤ j) :
    (j.choose p : ℝ) ≤ exp (j * exp (-g) + g * (j-p : ℝ)) := by
  rw [← sub_neg_eq_add, neg_mul_eq_neg_mul, mul_comm (-g), ← Nat.cast_sub hp, exp_sub,
    le_div_iff₀ (exp_pos _), exp_nat_mul, exp_nat_mul]
  refine le_trans (b := (1 + exp (-g))^j) ?_ (by
    gcongr; (set_option backward.isDefEq.respectTransparency false in
             let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
             have q3 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.normAtom ℝ q2 (rexp (-g))) (@Cash.Proof.aj ℝ _ _ _)
             have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (rexp (rexp (-g))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp (rexp (-g)))) q4
             have q6 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp (rexp
               (-g))) 1 Cash.Proof.eps))
             have q8 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp (-g))) (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.ajs ℝ _ _ _)
             have q9 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q11 := Cash.Proof.both _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
             have q12 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp (rexp (-g))) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp
               (-g)) 1 Cash.Proof.eps)))
             have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp (rexp (-g)))) (Cash.Proof.normNeg _ _ _ q8 q11) q12
             have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 (add_one_le_exp (rexp (-g)))
             have q16 := fun (q1 : ¬1 + rexp (-g) ≤ rexp (rexp (-g))) => have q7 := (@Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q3 q5 q6) (Cash.Proof.negLE _ _ _ q1) :);
               have q15 := (Cash.Proof.hadd _ _ _ _ _ q7 q14 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q11 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q15 :)
             exact Classical.byContradiction q16))
  rw [add_pow]
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ by positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hp)))
  rw [one_pow, one_mul, mul_comm]

set_option maxHeartbeats 4000000 in
lemma left_bound (ht : 0 < t) (hg : 10 ≤ g) (r : ℝ)
    {v : ℂ} {d : ℝ} (hv : ‖v‖ ≤ exp (d - 3*g)) {p j : ℕ} (hp : p ≤ j) :
    ‖left t g r v j p‖ ≤ exp (d * (j-p : ℝ) +
      (r*j + G t (2*g) j + j * exp (-g))) := by
  (set_option backward.isDefEq.respectTransparency false in
   have q1 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q2 := 2 * g
   let q3 := G t q2 j
   let q4 := d * (Nat.cast j - Nat.cast p) + (r * Nat.cast j + q3 + Nat.cast j * rexp (-g))
   have q5 := @congrArg _ Prop _ _ (fun _a => ‖_a‖ ≤ rexp q4) (left.eq_1 t g r v j p)
   have q6 := @NormedDivisionRing.toNormMulClass ℂ NormedField.toNormedDivisionRing
   let q7 := G t q2 p
   let q8 := r * Nat.cast j + q7
   let q9 := rexp q8
   let q10 := j - p
   have q11 := @norm_mul _ _ _ q6 (Complex.ofReal q9) (Nat.cast (Nat.choose j p) * v ^ q10)
   have q12 := @congrArg _ Prop _ _ (fun _a => _a ≤ rexp q4) q11
   have q13 := @Complex.norm_of_nonneg q9 (@LT.lt.le ℝ _ 0 q9 (exp_pos q8))
   have q14 := @congrArg ℝ Prop (‖Complex.ofReal q9‖) q9 (fun _a => _a * ‖Nat.cast (Nat.choose j p) * v ^ q10‖ ≤ rexp q4) q13
   have q15 := @norm_mul _ _ _ q6 (Nat.cast (Nat.choose j p)) (v ^ q10)
   have q16 := @congrArg _ Prop _ _ (fun _a => q9 * _a ≤ rexp q4) q15
   have q17 := @congrArg _ Prop _ _ (fun _a => q9 * (_a * ‖v ^ q10‖) ≤ rexp q4) (Complex.norm_natCast (Nat.choose j p))
   have q18 := @NormedDivisionRing.to_normOneClass ℂ NormedField.toNormedDivisionRing
   have q19 := @congrArg _ Prop _ _ (fun _a => q9 * (Nat.cast (Nat.choose j p) * _a) ≤ rexp q4) (@norm_pow _ _ q18 q6 v q10)
   have q20 := @IsOrderedRing.toPosMulMono _ _ _ instIsOrderedRing
   have q21 := @IsOrderedRing.toMulPosMono _ _ _ instIsOrderedRing
   have q22 := @norm_nonneg ℂ SeminormedAddCommGroup.toSeminormedAddGroup v
   have q23 := @IsOrderedRing.toZeroLEOneClass _ _ _ instIsOrderedRing
   have q24 := @mul_le_mul _ _ _ _ _ _ _ _ q20 q21 (choose_bound g hp) (@pow_le_pow_left₀ _ _ _ _ _ q20 q21 q22 hv q10) (@pow_nonneg _ _ _ _ q23 q20 q22 q10) (@LT.lt.le ℝ _ _ _ (@exp_pos _))
   have q25 := @mul_le_mul_of_nonneg_left _ _ _ _ _ _ _ q20 q24 (@LT.lt.le ℝ _ 0 q9 (exp_pos q8))
   have q26 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   let q27 := Nat.cast j * rexp (-g) + g * (Nat.cast j - Nat.cast p)
   have q28 := @congrArg _ Prop _ _ (fun _a => q9 * (rexp q27 * _a) ≤ rexp q4) (Eq.symm (exp_nat_mul (d - 3 * g) q10))
   have q29 := @Nat.cast_sub ℝ instRing.toAddGroupWithOne _ _ hp
   have q30 := @congrArg _ Prop _ _ (fun _a => q9 * (rexp q27 * rexp (_a * (d - 3 * g))) ≤ rexp q4) q29
   let q31 := (Nat.cast j - Nat.cast p) * (d - 3 * g)
   have q32 := @congrArg _ Prop _ _ (fun _a => q9 * _a ≤ rexp q4) (Eq.symm (exp_add q27 q31))
   let q33 := q27 + q31
   have q34 := @congrArg _ Prop _ _ (fun _a => _a ≤ rexp q4) (Eq.symm (exp_add q8 q33))
   let q35 := q8 + q33
   have q36 := @congrArg _ Prop _ _ (fun _a => _a) (propext (@exp_le_exp q35 q4))
   let q38 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q39 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q40 := @Cash.Proof.cLeaf ℝ q38 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q41 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q38 q3) q40
   let q42 := Cash.Proof.pre q7 1 Cash.Proof.eps
   let q43 := Cash.Proof.leaf ⟨1, 0, 0⟩ q42
   let q44 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
   have q45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q38 q7) q41 (@Cash.Proof.aj ℝ q38 q43 q44)
   have q46 := @Cash.Proof.cLeaf ℝ q38 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q47 := @Cash.Proof.cLeaf ℝ q38 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q48 := Cash.Proof.leaf ⟨0, 1, 0⟩ q42
   let q49 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
   have q50 := @Cash.Proof.both ℝ _ q43 q44 q48 q49 Cash.Proof.z Cash.Proof.z Cash.Proof.z q46 q47 (@Cash.Proof.azl ℝ q38 Cash.Proof.z)
   let q51 := q7 - q3
   let q52 := |q51|
   let q53 := Cash.Proof.pre q52 1 Cash.Proof.eps
   let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ q53
   have q55 := @Cash.Proof.aj ℝ q38 q54 (Cash.Proof.node q48 q49)
   have q56 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q38 q52) (@Cash.Proof.normNeg _ q38 _ _ _ q45 q50) q55
   let q57 := |q51|
   let q58 := -q51
   have q59 := @And.right (0 ≤ q57) (q51 ≤ q57 ∧ q58 ≤ q57 ∧ (q57 = q51 ∨ q57 = q58)) (@Cash.Rules.abs_rule ℝ q38 q51)
   have q60 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q56 (And.left q59)
   have q61 := @Cash.Proof.epsR ℝ q38 (Cash.Proof.pre r 1 Cash.Proof.eps)
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (Nat.cast j) _ _ _ 1 q61) rfl
   have q63 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q38 r) (@Cash.Proof.normAtom ℝ q38 (Nat.cast j)) q62
   have q64 := Cash.Proof.normAdd _ _ _ _ _ q63 (@Cash.Proof.normAtom ℝ q38 q7) (@Cash.Proof.aj ℝ _ _ q43)
   let q65 := Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps
   have q66 := Cash.Proof.preL (Nat.cast j) _ _ _ 1 (@Cash.Proof.epsL ℝ q38 q65)
   have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q66 rfl
   have q68 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q38 (Nat.cast j)) (@Cash.Proof.normAtom ℝ q38 (rexp (-g))) q67
   let q69 := Cash.Proof.pre g 1 Cash.Proof.eps
   have q70 := Cash.Proof.preR (Nat.cast p) _ _ _ 1 (@Cash.Proof.epsR ℝ q38 q69)
   have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q70 rfl
   have q72 := Cash.Proof.preR (Nat.cast j) _ _ _ 1 (@Cash.Proof.epsR ℝ q38 q69)
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 rfl
   have q74 := Cash.Proof.mulR _ _ _ _ _ _ q71 q73 (@Cash.Proof.aj ℝ _ _ _)
   have q75 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q38 g) (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q38 (Nat.cast j)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
     (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) q74
   have q76 := Cash.Proof.normAdd _ _ _ _ _ q68 q75 (@Cash.Proof.aj ℝ _ _ _)
   have q77 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q38 q69) rfl
   have q78 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q38 3) (@Cash.Proof.normAtom ℝ q38 g) q77
   have q79 := @Cash.Proof.cLeaf ℝ q38 q69 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
   have q80 := @Cash.Proof.ajs ℝ q38 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3, 0⟩ q69)
   have q81 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q38 d) (Cash.Proof.normNeg _ _ _ q78 q79) q80
   have q82 := Cash.Proof.preL (Nat.cast p) _ _ _ 1 (@Cash.Proof.epsL ℝ q38 q69)
   have q83 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) q82 rfl
   let q84 : ℝ := Cash.Proof.pre (Nat.cast p) 1 Cash.Proof.eps
   have q85 := Cash.Proof.preR d _ _ _ 1 (@Cash.Proof.epsR ℝ q38 q84)
   have q86 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q85 rfl
   have q87 := Cash.Proof.mulR _ _ _ _ _ _ q83 q86 (@Cash.Proof.aj ℝ _ _ _)
   have q88 := Cash.Proof.preL (Nat.cast j) _ _ _ 1 (@Cash.Proof.epsL ℝ q38 q69)
   have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 3, 0⟩) q88 rfl
   let q90 : ℝ := Cash.Proof.pre (Nat.cast j) 1 Cash.Proof.eps
   have q91 := Cash.Proof.preR d _ _ _ 1 (@Cash.Proof.epsR ℝ q38 q90)
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q91 rfl
   have q93 := Cash.Proof.mulR _ _ _ _ _ _ q89 q92 (@Cash.Proof.ajs ℝ _ _ _)
   have q94 := Cash.Proof.mulL _ _ _ _ _ _ q87 q93 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q95 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q38 (Nat.cast j)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
     (@Cash.Proof.ajs ℝ _ _ _)) q81 q94
   let q96 := Cash.Proof.pre (Nat.cast p) 1 q69
   have q97 := @Cash.Proof.aLeaf ℝ q38 q96 (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q98 := Cash.Proof.leaf ⟨2, 0, 0⟩ q96
   let q99 := Cash.Proof.pre d 1 q90
   let q100 := Cash.Proof.leaf ⟨1, 0, 0⟩ q99
   have q101 := Cash.Proof.right0 _ _ _ _ _ q97 (@Cash.Proof.aj ℝ q38 q98 q100)
   let q102 := Cash.Proof.pre (Nat.cast j) 1 q69
   have q103 := @Cash.Proof.aLeaf ℝ q38 q102 (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 2, 0⟩) rfl
   let q104 := Cash.Proof.pre d 1 q84
   let q105 := Cash.Proof.leaf ⟨0, 1, 0⟩ q104
   let q106 := Cash.Proof.leaf ⟨0, 2, 0⟩ q102
   have q107 := Cash.Proof.right1 _ _ _ _ _ q103 (@Cash.Proof.aj ℝ q38 q105 q106)
   let q108 := Cash.Proof.node q98 q100
   let q109 := Cash.Proof.node q105 q106
   have q110 := Cash.Proof.both _ _ _ _ _ _ _ q101 q107 (@Cash.Proof.aj ℝ q38 q108 q109)
   let q111 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast j) 1 q65)
   have q112 := @Cash.Proof.aj ℝ q38 q111 (Cash.Proof.node q108 q109)
   have q113 := Cash.Proof.normAdd _ _ _ _ _ q76 q95 (Cash.Proof.left1 _ _ _ _ _ q110 q112)
   let q114 := Cash.Proof.pre (Nat.cast j) 1 (Cash.Proof.pre r 1 Cash.Proof.eps)
   let q115 := Cash.Proof.leaf ⟨1, 0, 0⟩ q114
   let q116 := Cash.Proof.node q115 q100
   have q117 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q38 q115 q100) (@Cash.Proof.aj ℝ q38 q98 q116)
   let q118 := Cash.Proof.node q105 q43
   have q119 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q38 q43 q105) (@Cash.Proof.aj ℝ q38 q118 q106)
   let q120 := Cash.Proof.node q98 q116
   let q121 := Cash.Proof.node q118 q106
   have q122 := Cash.Proof.both _ _ _ _ _ _ _ q117 q119 (@Cash.Proof.aj ℝ q38 q120 q121)
   have q123 := @Cash.Proof.aj ℝ q38 q111 (Cash.Proof.node q120 q121)
   have q124 := Cash.Proof.normAdd _ _ _ _ _ q64 q113 (Cash.Proof.right1 _ _ _ _ _ q122 q123)
   have q125 := Cash.Proof.preL d _ _ _ 1 (@Cash.Proof.epsL ℝ q38 q84)
   have q126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q125 rfl
   have q127 := Cash.Proof.preL d _ _ _ 1 (@Cash.Proof.epsL ℝ q38 q90)
   have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q127 rfl
   have q129 := Cash.Proof.mulR _ _ _ _ _ _ q126 q128 (@Cash.Proof.ajs ℝ q38 q105 q100)
   have q130 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q38 d) (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q38 (Nat.cast j)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
     (@Cash.Proof.cLeaf ℝ _ q84 _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) q129
   have q131 := Cash.Proof.normAdd _ _ _ _ _ q130 (@Cash.Proof.normAdd ℝ _ _ _ _ q111 _ (@Cash.Proof.normAdd ℝ _ _ q3 q115 q49 _ q63 (@Cash.Proof.normAtom ℝ q38 q3) (@Cash.Proof.aj ℝ _ q115 q49)) q68 (@Cash.Proof.ajs ℝ _ _ q111))
     (@Cash.Proof.right1 ℝ _ q111 _ _ _ _ (@Cash.Proof.both ℝ _ q100 q105 q115 q49 q116 _ _ (@Cash.Proof.ajs ℝ _ q100 q115) (@Cash.Proof.aj ℝ _ q105 q49) (@Cash.Proof.aj ℝ _ q116 _)) (@Cash.Proof.aj ℝ _ q111 _))
   have q132 := @Cash.Proof.cLeaf ℝ q38 (Cash.Proof.pre (Nat.cast j) 1 q65) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q133 := @Cash.Proof.cLeaf ℝ q38 q114 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q134 := @Cash.Proof.cLeaf ℝ q38 q99 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q135 := Cash.Proof.both _ _ _ _ _ _ _ q133 q134 (@Cash.Proof.azl ℝ q38 Cash.Proof.z)
   have q136 := @Cash.Proof.cLeaf ℝ q38 q104 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q137 := Cash.Proof.both _ _ _ _ _ _ _ q136 q40 (@Cash.Proof.azl ℝ q38 Cash.Proof.z)
   have q138 := Cash.Proof.both _ _ _ _ _ _ _ q135 q137 (@Cash.Proof.azl ℝ q38 Cash.Proof.z)
   have q139 := Cash.Proof.both _ _ _ _ _ _ _ q132 q138 (@Cash.Proof.azl ℝ q38 Cash.Proof.z)
   have q140 := @Cash.Proof.left0 ℝ _ q105 q43 (Cash.Proof.leaf ⟨1, 0, 0⟩ q104) Cash.Proof.z q43 q136 (@Cash.Proof.azl ℝ q38 q43)
   have q141 := Cash.Proof.left0 _ _ _ _ _ q140 (@Cash.Proof.aj ℝ q38 q43 q106)
   let q142 := Cash.Proof.node q43 q106
   have q143 := Cash.Proof.right0 _ _ _ _ _ q141 (@Cash.Proof.aj ℝ q38 q142 q44)
   have q144 := @Cash.Proof.left1 ℝ _ q98 q116 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q114) (Cash.Proof.leaf ⟨0, 1, 0⟩ q99)) Cash.Proof.z q98 q135 (@Cash.Proof.azr ℝ q38 q98)
   have q145 := @Cash.Proof.aj ℝ q38 q98 (Cash.Proof.node q142 q44)
   have q146 := Cash.Proof.both _ _ _ _ _ _ _ q132 (Cash.Proof.both _ _ _ _ _ _ _ q144 q143 q145) (@Cash.Proof.azl ℝ _ _)
   have q147 := Cash.Proof.normSub _ _ _ _ _ q124 (Cash.Proof.normNeg _ _ _ q131 q139) q146
   have q149 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q38 q69) rfl
   have q150 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q38 2) (@Cash.Proof.normAtom ℝ q38 g) q149
   have q151 := @Cash.Proof.cLeaf ℝ q38 q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q152 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q38 (Nat.cast p)) q151
   have q153 := @Cash.Proof.ajs ℝ q38 (Cash.Proof.leaf ⟨1, 0, 0⟩ q90) (Cash.Proof.leaf ⟨0, 1, 0⟩ q84)
   have q154 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q38 (Nat.cast j)) q152 q153
   have q155 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q70 rfl
   have q156 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q72 rfl
   have q157 := Cash.Proof.mulR _ _ _ _ _ _ q155 q156 (@Cash.Proof.aj ℝ _ _ _)
   have q158 := @Cash.Proof.cLeaf ℝ q38 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q159 := Cash.Proof.leaf ⟨0, 1, 0⟩ q53
   have q160 := @Cash.Proof.normNeg ℝ _ q52 q54 q159 (@Cash.Proof.normAtom ℝ q38 q52) q158
   let q161 := Cash.Proof.leaf ⟨0, 2, 0⟩ q96
   let q162 := Cash.Proof.leaf ⟨2, 0, 0⟩ q102
   have q163 := @Cash.Proof.aj ℝ q38 (Cash.Proof.node q161 q159) q162
   have q164 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q38 q161 q159) q163
   have q165 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q150 q154 q157) q160 q164
   have q167 := @Cash.Proof.cLeaf ℝ q38 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have q168 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q38 10) q167
   have q169 := @Cash.Proof.ajs ℝ q38 (Cash.Proof.leaf ⟨1, 0, 0⟩ q69) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
   have q170 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q38 g) q168 q169
   have q171 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q170 hg
   have q172 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q38 Cash.Proof.eps) rfl
   have q173 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q38 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q38 (⟨10, 0, 0⟩) rfl) q172
   have q174 := @Cash.Proof.cLeaf ℝ q38 q69 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q175 := @Cash.Proof.azl ℝ q38 (Cash.Proof.leaf ⟨0, 2, 0⟩ q69)
   have q176 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q38) (Cash.Proof.normNeg _ _ _ q150 q174) q175
   have q178 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q38 q69) rfl
   have q180 := @Cash.Proof.aj ℝ q38 (Cash.Proof.leaf ⟨10, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q69)
   have q182 := @Cash.Proof.cLeaf ℝ q38 Cash.Proof.eps (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
   have q183 := @Cash.Proof.cLeaf ℝ q38 q69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q184 := Cash.Proof.both _ _ _ _ _ _ _ q182 q183 (@Cash.Proof.azl ℝ q38 Cash.Proof.z)
   have q186 := fun (q166 : ¬0 ≤ q2) => have q177 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q176 (Cash.Proof.negLE _ _ _ q166) :); have q179 := (Cash.Proof.hmul _ _ _ _ _ q177 (@Cash.Proof.hpos ℝ q38 (⟨1, 0, 1⟩) rfl) q178 :);
     have q181 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q173 q179 q180 :); have q185 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q171 q181 q184 :); (Cash.Proof.hfalse q185 :)
   have q187 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q165 (G_lip ht (Classical.byContradiction q186) hp)
   have q188 := @Cash.Proof.cLeaf ℝ q38 q96 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q189 := @Cash.Proof.right0 ℝ _ q161 q159 q98 Cash.Proof.z q159 q188 (@Cash.Proof.azl ℝ q38 q159)
   have q190 := @Cash.Proof.cLeaf ℝ q38 q102 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q191 := @Cash.Proof.left1 ℝ _ q43 q106 q162 Cash.Proof.z q43 q190 (@Cash.Proof.azr ℝ q38 q43)
   have q192 := @Cash.Proof.left0 ℝ _ q142 q44 q162 q43 (Cash.Proof.node q43 q44) q191 (@Cash.Proof.aj ℝ q38 q43 q44)
   have q193 := @Cash.Proof.aj ℝ q38 q159 (Cash.Proof.node q43 q44)
   have q196 := fun (q37 : ¬q35 ≤ q4) => have q148 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q147 (Cash.Proof.negLE _ _ _ q37) :); have q194 := (Cash.Proof.hadd _ _ _ _ _ q148 q187 (Cash.Proof.both _ _ _ _ _ _ _ q189 q192 q193) :);
     have q195 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q60 q194 (@Cash.Proof.both ℝ _ q54 _ q159 _ _ _ _ q158 (@Cash.Proof.both ℝ _ q48 q49 q43 q44 _ _ _ (@Cash.Proof.cLeaf ℝ _ q42 _ _ rfl) q40 (@Cash.Proof.azl ℝ q38 Cash.Proof.z))
     (@Cash.Proof.azl ℝ q38 Cash.Proof.z)) :); (Cash.Proof.hfalse q195 :)
   have q197 := Eq.mpr (id q34) (Eq.mpr (id q36) (Classical.byContradiction q196))
   have q198 := Eq.mpr (id q28) (Eq.mpr (id q30) (Eq.mpr (id q32) q197))
   have q199 := Eq.mpr (id q17) (Eq.mpr (id q19) (LE.le.trans q25 q198))
   have q200 := Eq.mpr (id q12) (Eq.mpr (id q14) (Eq.mpr (id q16) q199))
   exact Eq.mpr (id q5) q200)

end OAI.NumberTheory.RankCircuits.GScan
