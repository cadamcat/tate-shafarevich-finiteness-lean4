-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Selector

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Stage Filter

variable {K : Type} [Field K] {R : Stage K}

namespace Knife

variable (d : Knife)

/-- Symmetric tie form. -/
def tie (N : ℕ) (p : R.Point) (x y : R.A) :=
  p.e (x*y) - d.select N p x y - d.select N p y x

/-- Localization of one leg. -/
def Near (r a : ℝ) := d.lo r ≤ a ∧ a ≤ d.hi r

lemma Near.pos {d : Knife} {r a} (h : d.Near r a) (hr : 0 < r) : 0 < a :=
  (d.lo_pos hr).trans_le h.1

/-- Tie identity on positive slices. -/
def Tied (x y z : R.A) :=
  ∀ᶠ n in atTop, ∀ p : R.Point, p.e z = d.tie n p x y

variable (N : ℕ) (p : R.Point) {x y z : R.A}

lemma symmetric (x y) : d.tie N p x y = d.tie N p y x := by
  rw [tie,tie,mul_comm x y,sub_right_comm]

lemma tie_form : R.Form (d.tie N p) :=
  ((Form.mul.post (.slice _)).minus (d.form N p)).minus (d.form N p).flip

lemma tie_rate (x y) : R.Rate p.r (d.tie N p x y) :=
  ⟨((p.loc.ge _).sub (d.rate N p _ _).ge).sub (d.rate N p _ _).ge,
   ((p.loc.le _).sub (d.rate N p _ _).le).sub (d.rate N p _ _).le⟩

variable {d N p}

lemma near (hd : d.t = 1/2) {a b}
    (hx : R.Rate a x) (hy : R.Rate b y) (e : a+b=p.r)
    (h : d.tie N p x y ≠ 0) : d.Near p.r a := by
  have mid : d.lo p.r + d.hi p.r = p.r := by (set_option backward.isDefEq.respectTransparency false in
                                              rename_i qi1
                                              let q2 := lo d p.r + hi d p.r
                                              let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                              have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                              have q5 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                              have q6 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q5
                                              have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                              have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q6 q7
                                              let q9 := Cash.Proof.pre d.t 1 Cash.Proof.eps
                                              have q10 := @Cash.Proof.cLeaf ℝ q3 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 d.t) q10
                                              have q12 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                                              have q13 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 1 2) q8) q11 q12
                                              have q14 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q13 hd
                                              have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                              have q16 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q3 q9) rfl
                                              have q17 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ q9)
                                              have q18 := Cash.Proof.heqMul _ _ _ q14 (Cash.Proof.mulL _ _ _ _ _ _ q15 q16 q17)
                                              let q19 := Cash.Proof.pre p.r 1 Cash.Proof.eps
                                              have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q19) rfl
                                              have q21 := Cash.Proof.preL d.t _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q19)
                                              have q22 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q21 rfl
                                              have q23 := Cash.Proof.mulL _ _ _ _ _ _ q20 q22 (@Cash.Proof.aj ℝ _ _ _)
                                              have q25 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre d.eta 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 d.eta) q25
                                              have q27 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre d.eta 1 Cash.Proof.eps))
                                              have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 d.t) q26 q27
                                              have q29 := Cash.Proof.preL d.eta _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q19)
                                              have q30 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q29 rfl
                                              have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
                                              have q32 := Cash.Proof.mulL _ _ _ _ _ _ q30 q31 (@Cash.Proof.aj ℝ _ _ _)
                                              have q33 := Cash.Proof.normMul _ _ _ _ _ q28 (@Cash.Proof.normAtom ℝ q3 p.r) q32
                                              have q34 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d.eta 1 Cash.Proof.eps))
                                              have q35 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 d.t) (@Cash.Proof.normAtom ℝ q3 d.eta) q34
                                              have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
                                              have q37 := Cash.Proof.mulL _ _ _ _ _ _ q36 q31 (@Cash.Proof.aj ℝ _ _ _)
                                              have q38 := Cash.Proof.normMul _ _ _ _ _ q35 (@Cash.Proof.normAtom ℝ q3 p.r) q37
                                              have q39 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre d.eta 1 q19) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              let q40 := Cash.Proof.pre d.t 1 q19
                                              have q41 := @Cash.Proof.aLeaf ℝ q3 q40 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                              have q42 := Cash.Proof.both _ _ _ _ _ _ _ q39 q41 (@Cash.Proof.azl ℝ _ _)
                                              have q43 := @Cash.Proof.cLeaf ℝ q3 q40 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                              let q44 := lo d p.r + (d.t + d.eta) * p.r
                                              have q45 := Cash.Proof.normNeg q44 _ _ (Cash.Proof.normAdd _ _ _ _ _ q33 q38 q42) q43
                                              have q46 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 p.r) q45 (@Cash.Proof.aj ℝ _ _ _)
                                              have q47 := fun (q24 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 p.r) => Cash.Proof.certify _ _ _ _ q46 q24
                                              have q49 := @Cash.Proof.cLeaf ℝ q3 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q50 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 p.r) q49
                                              have q51 := Cash.Proof.normSub q44 _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q33 q38 q42) q50 (@Cash.Proof.ajs ℝ _ _ _)
                                              have q52 := fun (q48 : Cash.Proof.cmp Cash.Proof.Kind.gt p.r q2) => Cash.Proof.certify _ _ _ _ q51 q48
                                              have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q19) rfl
                                              have q55 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q40) rfl
                                              have q56 := Cash.Proof.mulL _ _ _ _ _ _ q54 q55 (@Cash.Proof.aj ℝ _ _ _)
                                              have q57 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q18 q23) q56
                                              have q59 := fun (q53 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) (Cash.Proof.leaf ⟨0, 2, 0⟩ q40))) => have q58 := (Cash.Proof.hadd _ _ _ _ _ q53 q57
                                                (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q49 (@Cash.Proof.cLeaf ℝ _ q40 _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q58 :)
                                              have q62 := fun (q1 : ¬q2 = p.r) => have q60 := (Or.resolve_left (Or.imp q47 q52 (Cash.Proof.neCases _ _ _ q1)) q59 :); have q61 := (Cash.Proof.hadd _ _ _ _ _
                                                (Cash.Proof.heqMul _ _ _ q18 q23) q60 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q49 (@Cash.Proof.cLeaf ℝ _ q40 _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q61 :)
                                              exact Classical.byContradiction q62)
  constructor
  · by_contra! lt
    exact h (by rw [tie,d.zero N p hx lt,d.raw N p hy (by (set_option backward.isDefEq.respectTransparency false in
                                                           rename_i qi1
                                                           let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                           let q3 := Cash.Proof.pre b 1 Cash.Proof.eps
                                                           have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q4
                                                           have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (hi d p.r)) q5 (@Cash.Proof.aj ℝ _ _ _)
                                                           have q8 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q9 := Cash.Proof.both _ _ _ _ _ _ _ q8 q4 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                           have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ a b _ _ _ (@Cash.Proof.normAtom ℝ _ a) (@Cash.Proof.normAtom ℝ q2 b) (@Cash.Proof.aj ℝ _ _ _)) q9
                                                           let q11 := Cash.Proof.pre p.r 1 Cash.Proof.eps
                                                           let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                                           have q13 := @Cash.Proof.ajs ℝ q2 q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                                                           have q14 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q3) q12)
                                                           have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 p.r) q10 (Cash.Proof.right1 _ _ _ _ _ q13 q14)
                                                           have q16 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q15 e
                                                           have q17 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre a 1 Cash.Proof.eps)
                                                           have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q17 rfl
                                                           have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q3) rfl
                                                           have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q11) rfl
                                                           have q21 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
                                                           have q22 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q3) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11))
                                                           have q23 := Cash.Proof.mulL _ _ _ _ _ _ q18 (Cash.Proof.mulL _ _ _ _ _ _ q19 q20 q21) q22
                                                           have q24 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ a _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ a _ _
                                                             (@Cash.Proof.normAtom ℝ _ a) q8) (@Cash.Proof.ajs ℝ _ _ _)) lt
                                                           have q25 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (lo d p.r)) (@Cash.Proof.normAtom ℝ q2 (hi d p.r)) (@Cash.Proof.ajs ℝ _ _ _)
                                                           have q26 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (hi d p.r) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q27 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (lo d p.r) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q28 := Cash.Proof.both _ _ _ _ _ _ _ q26 q27 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                           let q29 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (lo d p.r) 1 Cash.Proof.eps)
                                                           have q30 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hi d p.r) 1 Cash.Proof.eps)) (Cash.Proof.node q29 q12)
                                                           have q31 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q2 q12 q29) q30
                                                           have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 p.r) (Cash.Proof.normNeg _ _ _ q25 q28) q31
                                                           have q33 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q32 mid
                                                           have q34 := Cash.Proof.hadd _ _ _ _ _ q24 q33 (@Cash.Proof.both ℝ _ _ _ _ _ _ q12 _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.right0 ℝ _ q29 q12 _ _ q12 q27 (@Cash.Proof.azl ℝ _ q12))
                                                             (@Cash.Proof.aj ℝ _ _ q12))
                                                           have q35 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q16 q23) q34 (@Cash.Proof.both ℝ _ _ _ _ q12 _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q8
                                                             (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.left1 ℝ _ _ _ q12 _ _ (@Cash.Proof.cLeaf ℝ _ q11 _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                           have q37 := fun (q1 : ¬hi d p.r < b) => have q7 := (@Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q6 (Cash.Proof.negLT _ _ _ q1) :);
                                                             have q36 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q35 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q26 (@Cash.Proof.cLeaf ℝ _ q3 _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :);
                                                             (Cash.Proof.hfalse q36 :)
                                                           exact Classical.byContradiction q37)),mul_comm x y,sub_zero,sub_self])
  · by_contra! gt
    exact h (by rw [tie,d.raw N p hx gt,d.zero N p hy (by (set_option backward.isDefEq.respectTransparency false in
                                                           rename_i qi1
                                                           let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                           let q3 := Cash.Proof.pre (lo d p.r) 1 Cash.Proof.eps
                                                           have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (lo d p.r)) q4
                                                           let q6 := Cash.Proof.leaf ⟨0, 1, 0⟩ q3
                                                           have q7 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) q6
                                                           have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q5 q7
                                                           have q10 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (lo d p.r)) (@Cash.Proof.normAtom ℝ q2 (hi d p.r)) (@Cash.Proof.ajs ℝ _ _ _)
                                                           let q11 := Cash.Proof.pre (hi d p.r) 1 Cash.Proof.eps
                                                           have q12 := @Cash.Proof.cLeaf ℝ q2 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q13 := Cash.Proof.both _ _ _ _ _ _ _ q12 q4 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                           let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.r 1 Cash.Proof.eps)
                                                           let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                                                           have q16 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q2 q14 q6) (@Cash.Proof.aj ℝ q2 q15 (Cash.Proof.node q6 q14))
                                                           have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 p.r) (Cash.Proof.normNeg _ _ _ q10 q13) q16
                                                           have q18 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q17 mid
                                                           have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q11) rfl
                                                           have q20 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q3) rfl
                                                           have q21 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre p.r 1 Cash.Proof.eps)
                                                           have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q21 rfl
                                                           have q23 := Cash.Proof.mulL _ _ _ _ _ _ q20 q22 (@Cash.Proof.aj ℝ _ _ _)
                                                           have q24 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q3) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre p.r 1 Cash.Proof.eps)))
                                                           have q25 := Cash.Proof.heqMul _ _ _ q18 (Cash.Proof.mulL _ _ _ _ _ _ q19 q23 q24)
                                                           have q26 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q27 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q28 := Cash.Proof.both _ _ _ _ _ _ _ q26 q27 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                           have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ a b _ _ _ (@Cash.Proof.normAtom ℝ _ a) (@Cash.Proof.normAtom ℝ q2 b) (@Cash.Proof.ajs ℝ _ _ _)) q28
                                                           have q30 := @Cash.Proof.ajs ℝ q2 q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                                           let q31 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)
                                                           have q32 := @Cash.Proof.aj ℝ q2 q31 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) q14)
                                                           have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 p.r) q29 (Cash.Proof.right1 _ _ _ _ _ q30 q32)
                                                           have q34 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q33 e
                                                           have q35 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ a _ _ q15 _ (@Cash.Proof.normAtom ℝ _ a) (@Cash.Proof.normNeg ℝ _ _ _ q15 (@Cash.Proof.normAtom ℝ q2
                                                             (hi d p.r)) q12) (@Cash.Proof.ajs ℝ _ _ q15)) gt
                                                           have q36 := Cash.Proof.right0 _ _ _ _ _ q27 (@Cash.Proof.azl ℝ q2 q14)
                                                           have q37 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q15 q31) q14
                                                           have q38 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q2 q15 q31) q36 q37
                                                           have q39 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q25 (Cash.Proof.hadd _ _ _ _ _ q35 q34 q38) (@Cash.Proof.both ℝ _ _ _ _ q14 q31 _ _
                                                             (@Cash.Proof.right0 ℝ _ q15 q31 _ _ q31 q12 (@Cash.Proof.azl ℝ _ q31)) (@Cash.Proof.left1 ℝ _ _ _ q14 _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _))
                                                             (@Cash.Proof.aj ℝ _ q31 _))
                                                           have q41 := fun (q1 : ¬b < lo d p.r) => have q9 := (@Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q8 (Cash.Proof.negLT _ _ _ q1) :);
                                                             have q40 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q9 q39 (@Cash.Proof.both ℝ _ _ q6 q31 _ _ _ _ q26 (@Cash.Proof.cLeaf ℝ _ q3 _ _ rfl)
                                                             (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q40 :)
                                                           exact Classical.byContradiction q41)),sub_self,sub_zero])

variable {P Q V : R.Port}

lemma tie_port (hd : d.t = 1/2) (hx : R.Pos x) (hy : R.Pos y)
    (h : ∀ u v : R.Point, u.r + v.r = p.r → d.Near p.r u.r → d.Near p.r v.r →
      V (d.tie N p (u.e x) (v.e y))) :
    V (d.tie N p x y) := by
  refine ((d.tie_form N p).double (d.tie_rate N p) hx hy).port ?_
  intro i j a b jn
  by_cases hz : d.tie N p (R.slice i x) (R.slice j y) = 0
  · rw [hz]; exact V.zero
  have ha := near hd (jn.left _) (jn.right _) jn.eq hz
  rw [symmetric] at hz
  have hb := near hd (jn.right _) (jn.left _) jn.flip.eq hz
  exact h ⟨i,a,ha.pos p.pos,jn.left⟩ ⟨j,b,hb.pos p.pos,jn.right⟩ jn.eq ha hb

lemma tie_on (hd : d.t = 1/2) (hx : R.Pos x) (hy : R.Pos y)
    (hp : P.All) (hq : Q.All) (hv : V.All) (prod : P.Product Q V)
    (mx : P.On x) (my : Q.On y) : V (d.tie N p x y) :=
  tie_port hd hx hy (fun u v _ _ _ =>
    (d.tie_form N p).pass hp.hardy hq.hardy hv.hardy prod (mx u) (my v))

namespace Tied

lemma localize (h : d.Tied x y z) (hd : d.t = 1/2)
    (hx : R.Pos x) (hy : R.Pos y)
    (hv : V.All)
    (g : ∀ u v : R.Point, u.r + v.r = p.r → d.Near p.r u.r → d.Near p.r v.r →
      ∃ P Q : R.Port, P.All ∧ Q.All ∧ P.Product Q V ∧ P (u.e x) ∧ Q (v.e y)) :
    V (p.e z) := by
  obtain ⟨N,e⟩ := h.exists
  rw [e]
  refine tie_port hd hx hy (fun u v r a b => ?_)
  obtain ⟨P,Q,hp,hq,m,f,g⟩ := g u v r a b
  exact (d.tie_form N p).pass hp.hardy hq.hardy hv.hardy m f g

lemma on (h : d.Tied x y z) (hd : d.t = 1/2) (hx : R.Pos x) (hy : R.Pos y)
    (hp : P.All) (hq : Q.All) (hv : V.All) (prod : P.Product Q V)
    (mx : P.On x) (my : Q.On y) : V.On z :=
  fun _ => h.localize hd hx hy hv (fun _ _ _ _ _ => ⟨P,Q,hp,hq,prod,mx _,my _⟩)

lemma ideal (h : d.Tied x y z) (hd : d.t = 1/2) (hx : R.Pos x) (hy : R.Pos y)
    (hp : P.All) (hi : P.Ideal) (mx : P.On x) : P.On z :=
  h.on hd hx hy hp Port.top_all hp hi.product_top mx (fun _ => trivial)

lemma congr (h : d.Tied x y z) {x' y' z' : R.A} (h' : d.Tied x' y' z')
    (hd : d.t = 1/2) (hx : R.Pos x) (hy : R.Pos y)
    (hx' : R.Pos x') (hy' : R.Pos y')
    (hp : P.All) (hi : P.Ideal) (mx : P.On (x-x')) (my : P.On (y-y')) :
    P.On (z-z') := by
  obtain ⟨N,e,e'⟩ := (h.and h').exists
  intro p
  have a : P (d.tie N p (x-x') y) :=
    tie_on hd (hx.sub hx') hy hp Port.top_all hp hi.product_top mx (fun _ => trivial)
  have b : P (d.tie N p x' (y-y')) :=
    tie_on hd hx' (hy.sub hy') Port.top_all hp hp hi.product_top.symm (fun _ => trivial) my
  rw [(d.tie_form ..).sub1] at a
  rw [(d.tie_form ..).sub2] at b
  rw [map_sub,e,e', ← sub_add_sub_cancel _ (d.tie N p x' y)]
  exact a.add b

lemma scale (h : d.Tied x y z) (a b : K) :
    d.Tied (a • x) (b • y) ((a*b) • z) := by
  filter_upwards [h] with n e
  intro p
  rw [map_smul,e,(d.tie_form ..).smul1,(d.tie_form ..).smul2,smul_smul]

end Tied

/-! ## Diagonal -/

section

variable (hd : d.t = 1/2) (hp : P.All) (hq : Q.All)
         (prod : P.Product P Q) (twice : ∀ x, Q x → V (x+x))

include hd hp hq prod twice in
private lemma split_diag
    (hx : R.Pos x) (mx : P.On x)
    (h : V (d.tie N p x x)) {c : ℝ} (hc : c ≠ 0) :
    V (d.tie N p (R.below c x) (R.below c x)) ∧
    V (d.tie N p (R.above c x) (R.above c x)) := by
  let u := R.below c x
  let v := R.above c x
  have e : u+v=x := R.split hc x
  have quv : Q (d.tie N p u v) := by
    apply tie_on hd (hx.below hc) (hx.above hc) hp hp hq prod
    · intro s
      change P (R.slice s.i (R.below c x))
      rw [R.slice_below s.i hc x]
      exact (mx s).below hc
    · intro s
      change P (R.slice s.i (R.above c x))
      rw [R.slice_above s.i hc x]
      exact (mx s).above hc
  have m := d.tie_form N p
  have sum : V (d.tie N p u u + d.tie N p v v) := by
    rw [← e,m.add1,m.add2,m.add2,d.symmetric N p v u] at h
    have := h.sub (twice _ quv)
    convert this using 1
    abel
  have lu : R.Lt (c+c) (d.tie N p u u) :=
    m.pass lt_all.hardy lt_all.hardy lt_all.hardy
      (lt_prod hc hc) (R.below_lt _ _) (R.below_lt _ _)
  have gv : R.Gt (c+c) (d.tie N p v v) :=
    m.pass gt_all.hardy gt_all.hardy gt_all.hardy
      (gt_prod hc hc) (R.above_gt _ _) (R.above_gt _ _)
  have ne : c+c ≠ 0 := by (set_option backward.isDefEq.respectTransparency false in
                           let qq2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                           let qq3 := Cash.Proof.pre c 1 Cash.Proof.eps
                           have qq4 := @Cash.Proof.aLeaf ℝ qq2 qq3 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                           have qq5 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 c) (@Cash.Proof.normAtom ℝ qq2 c) qq4
                           have qq6 := @Cash.Proof.cLeaf ℝ qq2 qq3 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                           have qq7 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq3)
                           have qq8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq2) (Cash.Proof.normNeg _ _ _ qq5 qq6) qq7
                           have qq11 := @Cash.Proof.cLeaf ℝ qq2 qq3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have qq12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 c) qq11
                           have qq13 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq3)
                           have qq14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq2) qq12 qq13
                           have qq15 := fun (qq10 : Cash.Proof.cmp Cash.Proof.Kind.gt c 0) => Cash.Proof.certify _ _ _ _ qq14 qq10
                           have qq17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq2) (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                           have qq18 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq3)
                           have qq19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 c) qq17 qq18
                           have qq20 := fun (qq16 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 c) => Cash.Proof.certify _ _ _ _ qq19 qq16
                           have qq22 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq2 qq3) rfl
                           have qq23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq2 qq3) rfl
                           have qq25 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq2 qq3) rfl
                           have qq26 := @Cash.Proof.cLeaf ℝ qq2 qq3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have qq30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq2 qq3) rfl
                           have qq32 := @Cash.Proof.cLeaf ℝ qq2 qq3 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                           have qq34 := fun (qq1 : ¬c + c ≠ 0) => have qq9 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq8 (Classical.byContradiction qq1) :); have qq24 := (Cash.Proof.heqMul _ _ _
                             (Cash.Proof.heqMul _ _ _ qq9 qq22) qq23 :); have qq28 := (fun (qq21 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨0, 1, 0⟩ qq3)) => have qq27 := (Cash.Proof.hadd _ _ _ _ _ qq21
                             (Cash.Proof.heqMul _ _ _ qq24 qq25) qq26 :); (Cash.Proof.hfalse qq27 :) :); have qq29 := (Or.resolve_left (Or.imp qq15 qq20 (Cash.Proof.neCases _ _ _ hc)) qq28 :); have qq31 := (Cash.Proof.hmul _ _ _ _ _ qq29
                             (@Cash.Proof.hpos ℝ qq2 (⟨2, 0, 0⟩) rfl) qq30 :); have qq33 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq9 qq31 qq32 :); (Cash.Proof.hfalse qq33 :)
                           exact Classical.byContradiction qq34)
  have uok := sum.below ne
  have vok := sum.above ne
  rw [map_add,lu.below_eq ne,gv.below_zero ne,add_zero] at uok
  rw [map_add,lu.above_zero ne,gv.above_eq ne,zero_add] at vok
  exact ⟨uok,vok⟩

include hd hp hq prod twice in
/-- Diagonal tie detects the next layer. -/
theorem diagonal {W : R.Port}
    (strict : ∀ x, P x → V (x^2) → W x)
    (hx : R.Pos x) (mx : P.On x) (t : d.Tied x x z) (hz : V.On z) :
    W.On x := by
  obtain ⟨N,e⟩ := t.exists
  apply W.on_of_slab
  intro a b ha hab
  have hb := ha.trans hab
  let y := R.slab a b x
  have py : P y := mx.slab ha hb
  have sqon (p : R.Point) : V (p.e (y*y)) := by
    have got : V (d.tie N p y y) := by
      have bb := (split_diag hd hp hq prod twice hx mx (e p ▸ hz p) hb.ne').1
      exact (split_diag hd hp hq prod twice (hx.below hb.ne')
        (by
          intro s
          unfold Point.e
          rw [R.slice_below s.i hb.ne' x]
          exact (mx s).below hb.ne') bb ha.ne').2
    have sel := (d.form N p).pass hp.hardy hp.hardy hq.hardy prod py py
    rw [tie,sub_sub] at got
    simpa only [sub_add_cancel] using got.add (twice _ sel)
  have lo : R.Ge a y := (R.slab_gt _ _ _).ge ha.ne'
  have hi : R.Le b y := (R.slab_lt ha.ne' _ _).le hb.ne'
  apply strict _ py
  rw [sq]
  apply V.of_slice
  intro i
  by_cases g : R.slice i (y*y) = 0
  · rw [g]; exact V.zero
  obtain ⟨r,l,_,hr⟩ := bounded_slice ((ge_prod lo lo).slice i) ((le_prod hi hi).slice i) g
  exact sqon ⟨i,r,(add_pos ha ha).trans_le l,hr⟩

end

end Knife

namespace Game

open Real Encoder

variable (G : Game K) [G.Live] {z : Zoom K} {C g a b : ℝ} {x y : G.Signal}

theorem tie (hf : Fuel z C) {d : Knife} (hg : 32 ≤ g)
    (hd : exp (-g) ≤ d.eta) (hx : Width z a x) (hy : Width z b y) :
    G.Get g (fun U =>
      ∃ v, Width z (a+b+2*C*g) v ∧ ∀ w ∈ U, d.Tied (w.e x) (w.e y) (w.e v)) := by
  have hg' : 32 ≤ g+1 := by (set_option backward.isDefEq.respectTransparency false in
                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                             let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                             have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q5 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre g 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q6 := Cash.Proof.both _ _ _ _ _ _ _ q4 q5 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                             have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q6
                             have q8 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 1, 0⟩) (⟨31, 0, 0⟩) rfl
                             have q9 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨31, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps))
                             have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 32) q7 (Cash.Proof.right0 _ _ _ _ _ q8 q9)
                             have q12 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                             have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 32) q12
                             have q14 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                             have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 g) q13 q14
                             have q16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 hg
                             have q17 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 31, 0⟩) rfl
                             have q18 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 31, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps))
                             have q19 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q16 (Cash.Proof.right0 _ _ _ _ _ q17 q18)
                             have q20 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨31, 0, 0⟩) (⟨0, 31, 0⟩) rfl
                             have q21 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre g 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q22 := Cash.Proof.both _ _ _ _ _ _ _ q20 q21 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                             have q24 := fun (q1 : ¬32 ≤ g + 1) => have q11 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q10 (Cash.Proof.negLE _ _ _ q1) :); have q23 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q11 q19 q22 :);
                               (Cash.Proof.hfalse q23 :)
                             exact Classical.byContradiction q24)
  have hd' : exp (-(g+1)) ≤ d.eta :=
    (exp_le_exp.mpr (by (set_option backward.isDefEq.respectTransparency false in
                         let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                         have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre g 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 g) q3
                         have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre g 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q6 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                         have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAdd ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _))
                           (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))) (Cash.Proof.normNeg _ _ _ q4 q5) (Cash.Proof.left1 _ _ _ _ _ q5 q6)
                         have q9 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q11 := fun (q1 : ¬-(g + 1) ≤ -g) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 (Cash.Proof.negLE _ _ _ q1) :); have q10 := (Cash.Proof.hadd _ _ _ _ _ q8 (@Cash.Proof.hpos ℝ q2
                           (⟨1, 0, 0⟩) rfl) q9 :); (Cash.Proof.hfalse q10 :)
                         exact Classical.byContradiction q11) : -(g+1) ≤ -g)).trans hd
  refine ((G.selector hf hg' hd' hx hy).both
    (G.selector hf hg' hd' hy hx) le_rfl le_rfl).map ?_
  rintro U ⟨⟨u,wu,cu⟩,⟨v,wv,cv⟩⟩
  have := hf.big
  refine ⟨x*y-u-v, ?_, ?_⟩
  · exact ((((hx.mul hy).mono (by (set_option backward.isDefEq.respectTransparency false in
                                   let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                   have q3 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q3
                                   have q5 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                   have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 C) q4 q5
                                   have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 this
                                   have q8 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 Cash.Proof.eps))
                                   have q9 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q7 (Cash.Proof.right0 _ _ _ _ _ q3 q8)
                                   have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨33, 0, 0⟩) (⟨33, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                   have q11 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨33, 0, 0⟩) rfl) q10
                                   have q12 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                   have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 32) q12
                                   have q14 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                   have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 g) q13 q14
                                   have q16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 hg
                                   have q17 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨33, 0, 0⟩) (⟨0, 32, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q18 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps))
                                   have q19 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q11 q16 (Cash.Proof.right0 _ _ _ _ _ q17 q18)
                                   have q20 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre C 1 Cash.Proof.eps)
                                   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
                                   have q22 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre g 1 Cash.Proof.eps)
                                   have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q22) rfl
                                   have q24 := Cash.Proof.mulR _ _ _ _ _ _ q21 q23 (@Cash.Proof.aj ℝ _ _ _)
                                   have q25 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q9 q19 q24
                                   have q26 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ a b _ _ _ (@Cash.Proof.normAtom ℝ _ a) (@Cash.Proof.normAtom ℝ _ b) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normMul ℝ _ C _ _ _ _
                                     (@Cash.Proof.normAtom ℝ q2 C) (@Cash.Proof.normAdd ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ q2 g) (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.ajs ℝ _ _ _)) q24) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                     (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                   have q27 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre C 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q28 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q29 := Cash.Proof.both _ _ _ _ _ _ _ q27 q28 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                   have q30 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre C 1 (Cash.Proof.pre g 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q31 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q32 := Cash.Proof.both _ _ _ _ _ _ _ q30 q31 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                   have q33 := Cash.Proof.both _ _ _ _ _ _ _ q29 q32 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                   have q34 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ a b _ _ _ (@Cash.Proof.normAtom ℝ _ a) (@Cash.Proof.normAtom ℝ _ b) (@Cash.Proof.ajs ℝ _ _ _)) (Cash.Proof.normNeg _ _ _ q26 q33)
                                     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q28 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q31 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                   have q37 := fun (q1 : ¬a + b ≤ a + b + C * (g + 1)) => have q35 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q34 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                     have q36 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q25 q35 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q27 q30 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q36 :)
                                   exact Classical.byContradiction q37))).sub wu).sub (wv.mono (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                    let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                                    have q3 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre C 1 Cash.Proof.eps)
                                                                                                    have q4 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q3 rfl
                                                                                                    have q5 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre g 1 Cash.Proof.eps)
                                                                                                    have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q5) rfl
                                                                                                    have q7 := Cash.Proof.mulR _ _ _ _ _ _ q4 q6 (@Cash.Proof.aj ℝ _ _ _)
                                                                                                    have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 C) (@Cash.Proof.normAdd ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ _ g)
                                                                                                      (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q7
                                                                                                    have q9 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ b a _ _ _ (@Cash.Proof.normAtom ℝ _ b) (@Cash.Proof.normAtom ℝ _ a)
                                                                                                      (@Cash.Proof.aj ℝ _ _ _)) q8 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.ajs ℝ _ _ _)
                                                                                                      (@Cash.Proof.aj ℝ _ _ _))
                                                                                                    have q10 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ a b _ _ _ (@Cash.Proof.normAtom ℝ _ a)
                                                                                                      (@Cash.Proof.normAtom ℝ _ b) (@Cash.Proof.ajs ℝ _ _ _)) q8 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
                                                                                                      (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))) (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                                                                      (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                                                    have q11 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                    have q12 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre C 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                    have q13 := Cash.Proof.both _ _ _ _ _ _ _ q11 q12 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                                    have q14 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                    have q15 := Cash.Proof.both _ _ _ _ _ _ _ q13 q14 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                                    have q16 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre C 1 (Cash.Proof.pre g 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                    have q17 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                    have q18 := Cash.Proof.both _ _ _ _ _ _ _ q16 q17 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                                    have q19 := Cash.Proof.both _ _ _ _ _ _ _ q15 q18 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                                    have q20 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                                                    have q21 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q12
                                                                                                      (@Cash.Proof.azr ℝ _ _)) q14 (@Cash.Proof.azr ℝ _ _)) q18 q20
                                                                                                    have q22 := Cash.Proof.normSub _ _ _ _ _ q9 (Cash.Proof.normNeg _ _ _ q10 q19) q21
                                                                                                    have q24 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                    have q26 := fun (q1 : ¬b + a + C * (g + 1) ≤ a + b + C * (g + 1) + 1) => have q23 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q22
                                                                                                      (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q25 := (Cash.Proof.hadd _ _ _ _ _ q23 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q24 :);
                                                                                                      (Cash.Proof.hfalse q25 :)
                                                                                                    exact Classical.byContradiction q26)))).mono (by 
                                                                                   (set_option backward.isDefEq.respectTransparency false in
                                                                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                    let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                    have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q4
                                                                                    let q6 := Cash.Proof.pre C 1 Cash.Proof.eps
                                                                                    let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                                                                    have q8 := @Cash.Proof.ajs ℝ q3 q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                                    have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 C) q5 q8
                                                                                    have q10 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 this
                                                                                    have q11 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨31, 0, 28⟩) (⟨0, 31, 28⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                    have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨31, 0, 28⟩) (⟨31, 0, 28⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                                                                                    have q13 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 31, 28⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨31, 0, 28⟩ q6)
                                                                                    have q14 := Cash.Proof.hmul _ _ _ _ _ q10 (@Cash.Proof.hpos ℝ q3 (⟨31, 0, 28⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q11 q12 q13)
                                                                                    have q15 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                                                    have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 32) q15
                                                                                    let q17 := Cash.Proof.pre g 1 Cash.Proof.eps
                                                                                    have q18 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                                                    have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 g) q16 q18
                                                                                    have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 hg
                                                                                    have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                    have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 31⟩) (@Cash.Proof.epsR ℝ q3 q17) rfl
                                                                                    have q23 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q17)
                                                                                    have q24 := Cash.Proof.hmul _ _ _ _ _ q20 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 31⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q21 q22 q23)
                                                                                    have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                                                                                    have q26 := Cash.Proof.preL C _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q17)
                                                                                    have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 31⟩) q26 rfl
                                                                                    have q28 := Cash.Proof.mulR _ _ _ _ _ _ q25 q27 (@Cash.Proof.aj ℝ _ _ _)
                                                                                    have q29 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hadd ℝ _ _ _ _ _ q7 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q10
                                                                                      (@Cash.Proof.right0 ℝ _ _ q7 _ _ q7 q4 (@Cash.Proof.azl ℝ _ q7))) q24 q28
                                                                                    have q30 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 28⟩) (⟨0, 32, 28⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                                                                                    let q31 := Cash.Proof.pre C 1 q17
                                                                                    have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨32, 0, 28⟩) (⟨1, 0, 28⟩) (@Cash.Proof.epsR ℝ q3 q31) rfl
                                                                                    have q33 := Cash.Proof.mulL _ _ _ _ _ _ q30 q32 (@Cash.Proof.aj ℝ _ _ _)
                                                                                    have q34 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q29 (@Cash.Proof.hpos ℝ q3 (⟨32, 0, 28⟩) rfl) q33
                                                                                    have q35 := @Cash.Proof.aLeaf ℝ q3 q6 (⟨31, 0, 28⟩) (⟨0, 32, 28⟩) (⟨0, 1, 28⟩) rfl
                                                                                    have q36 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 31, 28⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 28⟩ q6)
                                                                                    have q37 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 31, 28⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 28⟩ q6)) (Cash.Proof.leaf
                                                                                      ⟨1, 0, 28⟩ q31)
                                                                                    have q38 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q35 q36) q37
                                                                                    have q39 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q14 q34 q38
                                                                                    let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)
                                                                                    let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)
                                                                                    have q42 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 a) (@Cash.Proof.normAtom ℝ q3 b) (@Cash.Proof.ajs ℝ q3 q40 q41)
                                                                                    have q43 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                                                    have q44 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 g) (@Cash.Proof.normOne ℝ q3) q43
                                                                                    have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                                                                                    have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
                                                                                    have q47 := Cash.Proof.mulR _ _ _ _ _ _ q45 q46 (@Cash.Proof.aj ℝ _ q7 _)
                                                                                    have q48 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 C) q44 q47
                                                                                    have q49 := @Cash.Proof.ajs ℝ q3 q40 (Cash.Proof.leaf ⟨1, 0, 0⟩ q31)
                                                                                    let q50 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) q40
                                                                                    have q51 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q41 q7) q49 (@Cash.Proof.aj ℝ q3 (Cash.Proof.node q7 q41) q50)
                                                                                    have q52 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q42 q48 q51) (@Cash.Proof.normOne ℝ q3) (@Cash.Proof.left0 ℝ _ _ q50 _ _ _
                                                                                      (@Cash.Proof.left0 ℝ _ q7 q41 _ _ _ (@Cash.Proof.ajs ℝ _ q7 _) (@Cash.Proof.aj ℝ _ _ q41)) (@Cash.Proof.aj ℝ _ _ q50))
                                                                                    have q53 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                    have q54 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q7
                                                                                    let q55 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q7
                                                                                    have q56 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q53 q54) (@Cash.Proof.aj ℝ q3 q55 q41)
                                                                                    have q57 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q55 q41) q50
                                                                                    have q58 := Cash.Proof.normAdd _ _ _ _ _ q52 (@Cash.Proof.normOne ℝ q3) (Cash.Proof.left0 _ _ _ _ _ q56 q57)
                                                                                    have q59 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q6) rfl
                                                                                    have q60 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 C) q59
                                                                                    have q61 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q26 rfl
                                                                                    have q62 := Cash.Proof.normMul _ _ _ _ _ q60 (@Cash.Proof.normAtom ℝ q3 g) q61
                                                                                    have q63 := Cash.Proof.normAdd _ _ _ _ _ q42 q62 (@Cash.Proof.left1 ℝ _ q41 q40 _ _ _ (@Cash.Proof.ajs ℝ _ q40 _) (@Cash.Proof.aj ℝ _ q41 _))
                                                                                    have q64 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q65 := @Cash.Proof.cLeaf ℝ q3 q31 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                    have q66 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q67 := Cash.Proof.both _ _ _ _ _ _ _ q65 q66 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                    have q68 := Cash.Proof.both _ _ _ _ _ _ _ q64 q67 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                    have q69 := @Cash.Proof.left1 ℝ _ q55 q41 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) Cash.Proof.z q55 q64 (@Cash.Proof.azr ℝ q3 q55)
                                                                                    have q70 := @Cash.Proof.aLeaf ℝ q3 q31 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q71 := Cash.Proof.both _ _ _ _ _ _ _ q70 q66 (@Cash.Proof.azr ℝ _ _)
                                                                                    have q72 := @Cash.Proof.aj ℝ q3 q55 (Cash.Proof.leaf ⟨0, 1, 0⟩ q31)
                                                                                    have q73 := Cash.Proof.normSub _ _ _ _ _ q58 (Cash.Proof.normNeg _ _ _ q63 q68) (Cash.Proof.both _ _ _ _ _ _ _ q69 q71 q72)
                                                                                    have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 28⟩) (⟨0, 1, 28⟩) (@Cash.Proof.epsR ℝ q3 q31) rfl
                                                                                    have q76 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 28⟩) (⟨2, 0, 28⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                    have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 28⟩) (⟨1, 0, 28⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                                                                                    have q78 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 28⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 28⟩ q6)
                                                                                    have q79 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 28⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 28⟩ q6)) (Cash.Proof.leaf
                                                                                      ⟨0, 1, 28⟩ q31)
                                                                                    have q80 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q76 q77 q78) q75 q79
                                                                                    have q82 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨0, 31, 28⟩) (⟨2, 0, 28⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q83 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 28⟩) (⟨1, 0, 28⟩) rfl
                                                                                    have q84 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                                    have q85 := @Cash.Proof.cLeaf ℝ q3 q31 (⟨1, 0, 28⟩) (⟨0, 1, 28⟩) rfl
                                                                                    have q86 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q82 q83 q84) q85 q84
                                                                                    have q89 := fun (q1 : ¬a + b + C * (g + 1) + 1 + 1 ≤ a + b + 2 * C * g) => have q74 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q73
                                                                                      (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q81 := (Cash.Proof.hmul _ _ _ _ _ q74 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 28⟩) rfl) q80 :);
                                                                                      have q87 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q39 q81 q86 :); have q88 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                                                                                      (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q87 q4 :); (Cash.Proof.hfalse q88 :)
                                                                                    exact Classical.byContradiction q89))
  intro w hw
  filter_upwards [cu w hw,cv w hw] with N e f
  intro p
  simp only [map_sub,map_mul,e,f,Knife.tie]

end Game
end OAI.NumberTheory.RankCircuits.Sharp
