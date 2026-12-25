-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Form

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

namespace Line

/-- Choice of orientation. -/
def turn (l : Line) : Bool → Line
  | false => l
  | true => -l

@[simp] lemma turn_false (l) : turn l false = l := rfl
@[simp] lemma turn_true (l) : turn l true = -l := rfl

@[simp] lemma axis_turn (l k) : (turn l k).axis = l.axis := by cases k <;> rfl

/-- Line through other two rays than the first; oriented by a boolean. -/
def other (l : Line) : Line :=
  ⟨l.axis, l.fst+1, l.fst+2, (by
    have : ∀ r : Fin 3, r+1 ≠ r+2 := by decide
    exact this _)⟩

def away (l : Line) := l.other.turn

lemma away_ne (l : Line) (k) : l.fst ≠ (l.away k).fst := by
  have : ∀ r : Fin 3, r ≠ r+1 ∧ r ≠ r+2 := by decide
  cases k
  · exact (this l.fst).1
  · exact (this l.fst).2

def meet (l : Line) (k : Bool) : Line :=
  ⟨l.axis, l.fst, (l.away k).fst, l.away_ne k⟩

@[simp] lemma axis_other (l) : (other l).axis = l.axis := rfl
@[simp] lemma axis_away (l k) : (away l k).axis = l.axis := by simp [away]
@[simp] lemma axis_meet (l k) : (meet l k).axis = l.axis := rfl

lemma fork_meet (l : Line) (k) : l.Fork (l.meet k) := ⟨rfl,rfl⟩

lemma fork_away (l k) : (away l k).Fork (-meet l k) := ⟨axis_away l k,rfl⟩

end Line

namespace Stage

variable {K : Type} [Field K] {R : Stage K} {x y : R.A} {i : R.I}
         {a b c r s t : ℝ} {l m : Line} {P : R.Port}

/-- A lower bound on slope, at positive rates. -/
def Slope (R : Stage K) (l : Line) (a : ℝ) (x : R.A) :=
  ∀ p : R.Point, R.Mark l (a*p.r) (p.e x)

/-- No nonzero marker at zero rate. -/
def Rooted (R : Stage K) (x : R.A) :=
  ∀ i, R.At i 0 → ∀ l, R.Mark l 0 (R.slice i x)

lemma Slope.slice (h : R.Slope l a x) (hx : R.Rooted x)
    (hi : R.At i r) (hr : 0 ≤ r) : R.Mark l (a*r) (R.slice i x) := by
  rcases hr.eq_or_lt with e|e
  · subst r; rw [mul_zero]; exact hx i hi l
  · exact h ⟨i,r,e,hi⟩

namespace Slope

lemma lower (h : R.Slope l b x) (e : a ≤ b) : R.Slope l a x :=
  fun p => (h p).lower (mul_le_mul_of_nonneg_right e p.pos.le)

lemma fork (h : R.Slope l a x) (e : l.Fork m) : R.Slope m a x :=
  fun p => (h p).fork e

lemma zero : R.Slope l a 0 := by
  intro p; rw [map_zero]; exact Port.zero _

lemma add (h : R.Slope l a x) (g : R.Slope l a y) : R.Slope l a (x+y) := by
  intro p; rw [map_add]; exact (h p).add (g p)

lemma sub (h : R.Slope l a x) (g : R.Slope l a y) : R.Slope l a (x-y) := by
  intro p; rw [map_sub]; exact (h p).sub (g p)

lemma high_eq (h : R.Slope l a x) (e : t < a) (p : R.Point) :
    R.high l t (p.e x) = p.e x :=
  (p.loc x).high_eq (h p) (by (set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1
                               let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                               have q3 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre t 1 Cash.Proof.eps)
                               have q4 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR p.r _ _ _ 1 q3) rfl
                               have q5 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) (@Cash.Proof.normAtom ℝ q2 p.r) q4
                               have q6 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre p.r 1 Cash.Proof.eps)
                               have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q6) rfl
                               have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) (@Cash.Proof.normAtom ℝ q2 p.r) q7
                               have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 (Cash.Proof.pre p.r 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q10 := Cash.Proof.normSub _ _ _ _ _ q5 (Cash.Proof.normNeg _ _ _ q8 q9) (@Cash.Proof.aj ℝ _ _ _)
                               have q12 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q12
                               have q14 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
                               have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) q13 q14
                               have q16 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q15 e
                               have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                               have q18 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.r 1 Cash.Proof.eps))
                               have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 p.r) q17 q18
                               have q20 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q19 (@Point.pos K qi1 R p)
                               have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR p.r _ _ _ 1 q3) rfl
                               have q22 := Cash.Proof.mulL _ _ _ _ _ _ q21 q7 (@Cash.Proof.aj ℝ _ _ _)
                               have q24 := fun (q1 : ¬t * p.r < a * p.r) => have q11 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 (Cash.Proof.negLT _ _ _ q1) :); have q23 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q11
                                 (Cash.Proof.hmul _ _ _ _ _ q16 q20 q22) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :);
                                 (Cash.Proof.hfalse q23 :)
                               exact Classical.byContradiction q24))

lemma high_zero (h : R.Slope (-l) a x) (e : -a < t) (p : R.Point) :
    R.high l t (p.e x) = 0 :=
  (p.loc x).high_zero (h p) (by (set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1
                                 let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                 have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                 let q4 := Cash.Proof.pre p.r 1 Cash.Proof.eps
                                 have q5 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                 have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 p.r) q3 q5
                                 have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 (@Point.pos K qi1 R p)
                                 let q8 := Cash.Proof.pre a 1 Cash.Proof.eps
                                 have q9 := @Cash.Proof.cLeaf ℝ q2 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 a) q9
                                 have q11 := @Cash.Proof.cLeaf ℝ q2 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q12 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
                                 have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) (Cash.Proof.normNeg _ _ _ q10 q11) q12
                                 have q14 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 e
                                 have q15 := Cash.Proof.preL p.r _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q8)
                                 have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                                 have q17 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q4)
                                 have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
                                 have q19 := Cash.Proof.mulR _ _ _ _ _ _ q16 q18 (@Cash.Proof.aj ℝ _ _ _)
                                 have q20 := Cash.Proof.preR p.r _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q8)
                                 have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
                                 have q22 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) (@Cash.Proof.normAtom ℝ q2 p.r) q21
                                 have q23 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre p.r 1 q8) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q24 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q4)
                                 have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
                                 have q26 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) (@Cash.Proof.normAtom ℝ q2 p.r) q25
                                 have q27 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 q4) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q28 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q22 q23) (Cash.Proof.normNeg _ _ _ q26 q27) (@Cash.Proof.aj ℝ _ _ _)
                                 have q31 := fun (q1 : ¬-(a * p.r) < t * p.r) => have q29 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q28 (Cash.Proof.negLT _ _ _ q1) :); have q30 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _
                                   (Cash.Proof.hmul _ _ _ _ _ q7 q14 q19) q29 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q23 q27 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q30 :)
                                 exact Classical.byContradiction q31))

end Slope

/-- Cut to a box of slopes. -/
def box (R : Stage K) (l : Line) (a b : ℝ) :=
  (R.high l a - R.high l b : R.A →ₗ[K] R.A)

lemma blade_box (hl : l.axis = spindle) (a b) : R.Blade (R.box l a b) :=
  (Blade.high hl a).minus (Blade.high hl b)

lemma lin_box (l a b) : R.Lin (R.box l a b) :=
  (Lin.high l a).minus (Lin.high l b)

lemma box_def : R.box l a b x = R.high l a x - R.high l b x := rfl

lemma box_flip (R : Stage K) (l a b x) :
    R.box l a b x = R.box (-l) (-b) (-a) x := by
  rw [box_def,box_def,sub_eq_sub_iff_add_eq_add]
  rw [R.high_split, add_comm, R.high_split]

lemma Port.ok.box (h : P x) (hs : P.Safe l) (a b) : P (R.box l a b x) :=
  (h.high hs a).sub (h.high hs b)

lemma Rate.box (h : R.Rate r x) (l a b) : R.Rate r (R.box l a b x) :=
  ⟨h.ge.box (ge_all l) _ _,h.le.box (le_all l) _ _⟩

lemma Rate.box_lo (h : R.Rate r x) (hr : 0 ≤ r) (e : a ≤ b) (l) :
    R.Mark l (a*r) (R.box l a b x) :=
  (h.mark_high l a).sub ((h.mark_high l b).lower (by (set_option backward.isDefEq.respectTransparency false in
                                                      let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                      have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 a) q3
                                                      have q5 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                                      have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q4 q5
                                                      have q7 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q6 e
                                                      have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                      have q9 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps))
                                                      have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 r) q8 q9
                                                      have q11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 hr
                                                      have q12 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre a 1 Cash.Proof.eps)
                                                      have q13 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR r _ _ _ 1 q12) rfl
                                                      have q14 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre r 1 Cash.Proof.eps)
                                                      have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL b _ _ _ 1 q14) rfl
                                                      have q16 := Cash.Proof.mulL _ _ _ _ _ _ q13 q15 (@Cash.Proof.aj ℝ _ _ _)
                                                      have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR r _ _ _ 1 q12) rfl
                                                      have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) (@Cash.Proof.normAtom ℝ q2 r) q17
                                                      have q19 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b 1 (Cash.Proof.pre r 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ b r _ _ _ (@Cash.Proof.normAtom ℝ q2 b) (@Cash.Proof.normAtom ℝ q2 r) q15) q19
                                                      have q21 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 (Cash.Proof.pre a 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1
                                                        (Cash.Proof.pre r 1 Cash.Proof.eps)))
                                                      have q24 := fun (q1 : ¬a * r ≤ b * r) => have q22 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q18 q20 q21) (Cash.Proof.negLE _ _ _ q1) :);
                                                        have q23 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q7 q11 q16) q22 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q19
                                                        (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q23 :)
                                                      exact Classical.byContradiction q24)))

lemma Rate.box_hi (h : R.Rate r x) (hr : 0 ≤ r) (e : a ≤ b) (l) :
    R.Mark (-l) (-b*r) (R.box l a b x) := by
  rw [box_flip]
  exact h.box_lo hr (neg_le_neg e) _

/-- Output y calculated slice-wise from x at positive rates. -/
def Matches (R : Stage K) (f : R.A → R.A) (x y : R.A) :=
  ∀ p : R.Point, p.e y = f (p.e x)

namespace Matches

variable {f g : R.A → R.A} {z : R.A}

lemma trans (h : R.Matches f x y) (g' : R.Matches g y z) :
    R.Matches (fun x => g (f x)) x z :=
  fun p => (g' p).trans (congrArg _ (h p))

lemma slope (h : R.Matches (R.high l a) x y) : R.Slope l a y :=
  fun p => (h p).symm ▸ (p.loc x).mark_high _ _

lemma low (h : R.Matches (R.box l a b) x y) (e : a ≤ b) : R.Slope l a y :=
  fun p => (h p).symm ▸ (p.loc x).box_lo p.pos.le e l


lemma upper (h : R.Matches (R.box l a b) x y) (e : a ≤ b) : R.Slope (-l) (-b) y :=
  fun p => (h p).symm ▸ (p.loc x).box_hi p.pos.le e l

lemma diff (h : R.Matches (R.high l a) x y) (h' : R.Matches (R.high l b) x z) :
    R.Matches (R.box l a b) x (y-z) := by
  intro p; rw [map_sub,h p,h' p,box_def]

end Matches

lemma Slope.all (h : R.Slope l a x) (e : t < a) :
    R.Matches (R.high l t) x x :=
  fun p => (h.high_eq e p).symm

lemma Slope.none (h : R.Slope (-l) a x) (e : -a < t) :
    R.Matches (R.high l t) x 0 := by
  intro p; rw [map_zero,h.high_zero e p]

/-- Split realizes the tilted cut. -/
lemma matches_split (hx : R.Slope l a x) (hy : R.Slope (-l) b y)
    (h : t < a) (h' : -b < t) : R.Matches (R.high l t) (x+y) x := by
  intro p; rw [map_add,map_add,hx.high_eq h, hy.high_zero h',add_zero]

end Stage

end OAI.NumberTheory.RankCircuits.Sharp
