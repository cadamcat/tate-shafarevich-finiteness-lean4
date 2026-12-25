-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Knife
public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Track
public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Game

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

/-! ## Triples -/

abbrev Trio (α : Type*) := Fin 3 → α

def tray {α : Type*} (a b c : α) : Trio α := ![a,b,c]

section
variable {α : Type*}
@[simp] lemma tray0 (a b c : α) : tray a b c 0 = a := rfl
@[simp] lemma tray1 (a b c : α) : tray a b c 1 = b := rfl
@[simp] lemma tray2 (a b c : α) : tray a b c 2 = c := rfl

lemma tray_eta (x : Trio α) : tray (x 0) (x 1) (x 2) = x := by
  funext i; fin_cases i <;> rfl

lemma in_tray {a b c : α} {P : α → Prop} (ha : P a) (hb : P b) (hc : P c) :
    ∀ j, P (tray a b c j) := by
  intro j; fin_cases j
  · exact ha
  · exact hb
  · exact hc

lemma three {P : Fin 3 → Prop} (a : P 0) (b : P 1) (c : P 2) : ∀ i, P i := by
  intro i; fin_cases i
  · exact a
  · exact b
  · exact c

def Trio.total [Add α] (x : Trio α) := x 0 + (x 1 + x 2)

/-- Cyclic shift. -/
def Trio.shift (j : Fin 3) (x : Trio α) : Trio α := fun i => x (j+i)

@[simp] lemma Trio.total_shift [AddCommMonoid α] (j) (x : Trio α) :
    (x.shift j).total = x.total := by
  unfold total shift
  simp only [← add_assoc]
  refine three (P := fun j => x (j+0)+x (j+1)+x (j+2) = _) rfl ?_ ?_ j
  · exact (add_rotate _ _ _).symm
  · exact add_rotate _ _ _
end

/-- Barycenter. -/
def Trio.avg (t x : Trio ℝ) := t 0 * x 0 + (t 1 * x 1 + t 2 * x 2)

/-- Shape restriction on contributing fractions. -/
structure Interior (t : Trio ℝ) : Prop where
  nonneg i : 0 ≤ t i
  upper i : t i ≤ 0.95
  total : t.total = 1

variable {K : Type} [Field K]

namespace Stage

def corner : Knife := ⟨0.9,0.01,by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                    have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                    have q4 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q2 10)
                                    have q5 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                    have q6 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                    have q7 := Cash.Proof.invConst _ _ _ (Cash.Proof.powDouble _ _ _ _ q4 q5) q6
                                    have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                    have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 1) q7 q8
                                    have q10 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (Nat.cast 1) (10 ^ 2)) q9
                                    have q11 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 99⟩) (⟨0, 1, 99⟩) rfl
                                    have q12 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q2 1 2) q10) q11
                                    have q13 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 99⟩ Cash.Proof.eps)
                                    have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q12 q13
                                    have q16 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 99⟩) rfl) q8
                                    have q17 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 99⟩) (⟨1, 0, 99⟩) rfl
                                    have q19 := fun (q1 : @Not (@LT.lt ℝ _ 0 (OfScientific.ofScientific 1 true 2))) => have q15 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 (Cash.Proof.negLT _ _ _ q1) :);
                                      have q18 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q15 q16 q17 :); (Cash.Proof.hfalse q18 :)
                                    exact Classical.byContradiction q19),by (set_option backward.isDefEq.respectTransparency false in
                                                                             let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                             have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                             have q4 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q2 10)
                                                                             have q5 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                             have q6 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                             have q7 := Cash.Proof.invConst _ _ _ (Cash.Proof.powDouble _ _ _ _ q4 q5) q6
                                                                             have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                             have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 1) q7 q8
                                                                             have q10 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (Nat.cast 1) (10 ^ 2)) q9
                                                                             have q11 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                             have q12 := Cash.Proof.mLeaf _ _ _ (⟨9, 0, 0⟩) (⟨1, 0, 9⟩) (⟨9, 0, 9⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                             have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 9) (Cash.Proof.invConst _ _ _ q4 q11) q12
                                                                             have q14 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (Nat.cast 9) (10 ^ 1)) q13
                                                                             have q15 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨9, 0, 9⟩) (⟨0, 9, 9⟩) rfl
                                                                             have q16 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q2 9 1) q14) q15
                                                                             have q17 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 99⟩) (⟨0, 9, 9⟩) (⟨0, 89, 99⟩) rfl
                                                                             have q18 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q2 1 2) q10) q16 q17
                                                                             have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨89, 0, 99⟩) (⟨89, 0, 99⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                             have q21 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨89, 0, 99⟩) rfl) q20
                                                                             have q22 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 89, 99⟩) (⟨89, 0, 99⟩) rfl
                                                                             have q24 := fun (q1 : @Not (@LT.lt ℝ _ (OfScientific.ofScientific 1 true 2) (OfScientific.ofScientific 9 true 1))) =>
                                                                               have q19 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 (Cash.Proof.negLT _ _ _ q1) :);
                                                                               have q23 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q19 q21 q22 :); (Cash.Proof.hfalse q23 :)
                                                                             exact Classical.byContradiction q24),by 
                                                                            (set_option backward.isDefEq.respectTransparency false in
                                                                             let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                             have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                             have q4 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q2 10)
                                                                             have q5 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                             have q6 := Cash.Proof.mLeaf _ _ _ (⟨9, 0, 0⟩) (⟨1, 0, 9⟩) (⟨9, 0, 9⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                             have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 9) (Cash.Proof.invConst _ _ _ q4 q5) q6
                                                                             have q8 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (Nat.cast 9) (10 ^ 1)) q7
                                                                             have q9 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                             have q10 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                             have q11 := Cash.Proof.invConst _ _ _ (Cash.Proof.powDouble _ _ _ _ q4 q9) q10
                                                                             have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                             have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 1) q11 q12
                                                                             have q14 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (Nat.cast 1) (10 ^ 2)) q13
                                                                             have q15 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨9, 0, 9⟩) (⟨1, 0, 99⟩) (⟨91, 0, 99⟩) rfl
                                                                             have q16 := Cash.Proof.normAdd _ _ _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q2 9 1) q8) (Eq.trans (@Cash.Rules.decimalNeg ℝ q2 1 2) q14) q15
                                                                             have q17 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                             have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q17
                                                                             have q19 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨91, 0, 99⟩) (⟨0, 1, 0⟩) (⟨0, 9, 99⟩) rfl
                                                                             have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9, 0, 99⟩) (⟨9, 0, 99⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                             have q22 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨9, 0, 99⟩) rfl) q21
                                                                             have q23 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 9, 99⟩) (⟨9, 0, 99⟩) rfl
                                                                             have q25 := fun (q1 : @Not (@LT.lt ℝ _ (OfScientific.ofScientific 9 true 1 + OfScientific.ofScientific 1 true 2) 1)) =>
                                                                               have q20 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q16 q18 q19) (@Cash.Proof.negLT ℝ _ _ _ q1) :);
                                                                               have q24 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q20 q22 q23 :); (Cash.Proof.hfalse q24 :)
                                                                             exact Classical.byContradiction q25)⟩

variable {R : Stage K} (n : ℕ) (p : R.Point)

/-- Triform. -/
def tri (X : Trio R.A) :=
  p.e (X 0 * (X 1 * X 2)) -
    (corner.select n p (X 0) (X 1 * X 2) +
      (corner.select n p (X 1) (X 2 * X 0) +
        corner.select n p (X 2) (X 0 * X 1)))

namespace tri

lemma sign {x : R.A} (hx : R.Pos x) (sq : x*x = 1) :
    tri n p (fun _ => x) = (-2 : K) • p.e x := by
  rw [tri,sq,mul_one,corner.unit _ _ hx,neg_smul, two_smul K]; abel

lemma tray_eq (X : Trio R.A) : tri n p (tray (X 0) (X 1) (X 2)) = tri n p X := rfl

lemma cycle (x y z) : tri n p (tray y z x) = tri n p (tray x y z) := by
  simp only [tri,tray0,tray1,tray2,mul_comm,mul_left_comm,
    add_comm,add_left_comm]

lemma shift (X) : ∀ j, tri n p (Trio.shift j X) = tri n p X :=
  three rfl (cycle n p (X 0) (X 1) (X 2)) (cycle n p (X 2) (X 0) (X 1)).symm

lemma lin1 (y z) : R.Lin (fun x => tri n p (tray x y z)) := by
  have f := corner.form n p
  exact ((Lin.slice p.i).comp (Lin.right (y*z))).minus
    ((f.lin1 (y*z)).plus (((f.lin2 y).comp (Lin.left z)).plus
      ((f.lin2 z).comp (Lin.right y))))

lemma lin2 (x z) : R.Lin (fun y => tri n p (tray x y z)) := by
  simp_rw [← cycle n p x]
  exact lin1 n p z x

lemma lin3 (x y) : R.Lin (fun z => tri n p (tray x y z)) := by
  simp_rw [fun z => cycle n p z x y]
  exact lin1 n p x y

variable {X Y : Trio R.A}

/-- Difference telescope. -/
lemma diff (X Y : Trio R.A) :
    tri n p X - tri n p Y =
      tri n p (tray (X 0 - Y 0) (X 1) (X 2)) +
      tri n p (tray (Y 0) (X 1 - Y 1) (X 2)) +
      tri n p (tray (Y 0) (Y 1) (X 2 - Y 2)) := by
  have a := (lin1 n p (X 1) (X 2)).sub (X 0) (Y 0)
  have b := (lin2 n p (Y 0) (X 2)).sub (X 1) (Y 1)
  have c := (lin3 n p (Y 0) (Y 1)).sub (X 2) (Y 2)
  rw [a,b,c,tray_eq,tray_eq,sub_add_sub_cancel,sub_add_sub_cancel]

lemma rate (X) : R.Rate p.r (tri n p X) := by
  have add : ∀ {x y}, R.Rate p.r x → R.Rate p.r y → R.Rate p.r (x+y) :=
    fun a b => ⟨a.ge.add b.ge,a.le.add b.le⟩
  have sub : ∀ {x y}, R.Rate p.r x → R.Rate p.r y → R.Rate p.r (x-y) :=
    fun a b => ⟨a.ge.sub b.ge,a.le.sub b.le⟩
  exact sub (p.loc _) (add (corner.rate ..) (add (corner.rate ..) (corner.rate ..)))

/-- Preservation of a grading by any additive monoid. -/
lemma grade {M : Type*} [AddCommMonoid M] {B : M → R.Port}
    (st : ∀ a, (B a).Hardy) (mul : ∀ {a b}, (B a).Product (B b) (B (a+b)))
    {d : Trio M} (hx : ∀ i, B (d i) (X i)) :
    B d.total (tri n p X) := by
  have s i j k (e : d i + (d j + d k) = d.total) :
      B d.total (corner.select n p (X i) (X j * X k)) := by
    rw [← e]
    exact (corner.form n p).pass (st _) (st _) (st _) mul (hx i) (mul (hx j) (hx k))
  exact ((mul (hx 0) (mul (hx 1) (hx 2))).slice p.i).sub
    ((s 0 1 2 rfl).add
      ((s 1 2 0 (d.total_shift 1)).add (s 2 0 1 (d.total_shift 2))))

variable {d : Trio ℝ} {l : Line}

lemma ge (hx : ∀ i, R.Ge (d i) (X i)) : R.Ge d.total (tri n p X) :=
  grade n p (B := R.Ge) (fun _ => ge_all.hardy) (fun {_ _} => ge_prod) hx

lemma graded (hx : ∀ i, R.Rate (d i) (X i)) : R.Rate d.total (tri n p X) :=
  ⟨ge n p (fun i => (hx i).ge),
   grade n p (B := R.Le) (fun _ => le_all.hardy) (fun {_ _} => le_prod) (fun i => (hx i).le)⟩

lemma mark (hl : l.axis ≠ spindle) (hx : ∀ i, R.Mark l (d i) (X i)) :
    R.Mark l d.total (tri n p X) :=
  grade n p (B := R.Mark l) (fun _ => mark_hardy hl) (fun {_ _} => mark_prod) hx

lemma track {T : R.Track} {k : Trio ℕ} (hx : ∀ i, T.port (k i) (d i) (X i)) :
    T.port k.total d.total (tri n p X) :=
  grade n p (B := fun e : ℕ × ℝ => T.port e.1 e.2)
    (fun _ => (T.all _ _).hardy) (fun {_ _} => T.prod _ _ _ _)
    (d := fun i => (k i, d i)) hx

lemma ink1 {h : R.Hue} {x} (hx : h.ink x) (y z) :
    h.ink (tri n p (tray x y z)) := by
  have f := corner.form n p
  have t := h.all.hardy
  have u := Port.top_all (R := R) |>.hardy
  have m := h.ideal.product_top
  exact ((h.ideal hx (y*z)).slice p.i).sub
    ((f.pass t u t m hx trivial).add
      ((f.pass u t t m.symm (x := y) trivial (m.symm (x := z) trivial hx)).add
        (f.pass u t t m.symm (x := z) trivial (h.ideal hx y))))

lemma ink {h : R.Hue} (e : ∀ i, h.ink (X i - Y i)) :
    h.ink (tri n p X - tri n p Y) := by
  rw [diff, ← cycle n p (Y 0) (X 1 - Y 1), cycle n p (X 2 - Y 2)]
  exact ((ink1 n p (e 0) ..).add (ink1 n p (e 1) ..)).add (ink1 n p (e 2) ..)

lemma exclude (hx : ∀ i, R.Rate (d i) (X i)) (h : ∀ i, 0 ≤ d i) (e : d.total = p.r)
    (t : 0.95 * p.r < d 0) :
    tri n p X = 0 := by
  rw [tri, corner.raw n p (hx 0), corner.zero n p (hx 1), corner.zero n p (hx 2),
      add_zero,add_zero,sub_self]
  all_goals
    simp only [Knife.lo, Knife.hi, corner]
    (first
     | (set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q2 := @Nat.instNeZeroSucc 2
        let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
        have q4 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
          (h (@OfNat.ofNat (Fin 3) 1 _))
        have q5 := @Cash.Proof.normAtom ℝ q3 (d (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 0))))
        have q6 := @Cash.Proof.normAtom ℝ q3 (d (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 1))))
        have q7 := @Cash.Proof.normAtom ℝ q3 (d (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 2))))
        have q8 := Cash.Proof.normAdd _ _ _ _ _ q6 q7 (@Cash.Proof.aj ℝ _ _ _)
        let q9 := @Cash.Proof.pre Real q3 (d (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 0)))) (nat_lit 1)
          (@Cash.Proof.eps Real q3)
        let q10 := @Cash.Proof.pre Real q3 (d (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 1)))) (nat_lit 1)
          (@Cash.Proof.eps Real q3)
        let q11 := @Cash.Proof.pre Real q3 (d (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 2)))) (nat_lit 1)
          (@Cash.Proof.eps Real q3)
        have q12 := @Cash.Proof.ajs ℝ q3 (@Cash.Proof.leaf Real q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q9) (@Cash.Proof.node Real q3 (@Cash.Proof.leaf Real q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q10)
          (@Cash.Proof.leaf Real q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q11))
        have q13 := @Cash.Proof.cLeaf ℝ q3 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q14 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q15 := @Cash.Proof.cLeaf ℝ q3 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q16 := Cash.Proof.both _ _ _ _ _ _ _ q14 q15 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
        have q17 := Cash.Proof.both _ _ _ _ _ _ _ q16 q13 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
        have q18 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q5 q8 q12) q17
        have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 p.r) q18 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
        have q20 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q19 e
        have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
        have q22 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q3 10)
        have q23 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
        have q24 := Cash.Proof.mLeaf _ _ _ (⟨9, 0, 0⟩) (⟨1, 0, 9⟩) (⟨9, 0, 9⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
        have q25 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 9) (Cash.Proof.invConst _ _ _ q22 q23) q24
        have q26 := Eq.trans (@Cash.Rules.div_rule ℝ q3 (Nat.cast 9) (10 ^ 1)) q25
        have q27 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
        have q28 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
        have q29 := Cash.Proof.invConst _ _ _ (Cash.Proof.powDouble _ _ _ _ q22 q27) q28
        have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
        have q31 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 1) q29 q30
        have q32 := Eq.trans (@Cash.Rules.div_rule ℝ q3 (Nat.cast 1) (10 ^ 2)) q31
        have q33 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 99⟩) (⟨0, 1, 99⟩) rfl
        have q34 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q3 1 2) q32) q33
        have q35 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨9, 0, 9⟩) (⟨0, 1, 99⟩) (⟨89, 0, 99⟩) rfl
        have q36 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q3 9 1) q26) q34 q35
        let q37 := Cash.Proof.pre p.r 1 Cash.Proof.eps
        have q38 := Cash.Proof.mLeaf _ _ _ (⟨89, 0, 99⟩) (⟨1, 0, 0⟩) (⟨89, 0, 99⟩) (@Cash.Proof.epsL ℝ q3 q37) rfl
        have q39 := Cash.Proof.normMul _ _ _ _ _ q36 (@Cash.Proof.normAtom ℝ q3 p.r) q38
        have q40 := @Cash.Proof.cLeaf ℝ q3 q37 (⟨89, 0, 99⟩) (⟨0, 89, 99⟩) rfl
        have q41 := Cash.Proof.normSub _ _ _ _ _ q7 (Cash.Proof.normNeg _ _ _ q39 q40) (@Cash.Proof.aj ℝ _ _ _)
        have q43 := @Cash.Proof.cLeaf ℝ q3 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q44 := @Cash.Proof.azr ℝ q3 (@Cash.Proof.leaf Real q3 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q10)
        have q45 := @Cash.Proof.aLeaf ℝ q3 q37 (⟨1, 0, 0⟩) (⟨0, 89, 99⟩) (⟨11, 0, 99⟩) rfl
        have q46 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨11, 0, 99⟩ q37) (@Cash.Proof.leaf Real q3 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q9)
        have q47 := @Cash.Proof.aj ℝ q3 (@Cash.Proof.leaf Real q3 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q10) (@Cash.Proof.node Real q3 (@Cash.Proof.leaf Real q3 { p := nat_lit 11, n := nat_lit 0, d := nat_lit 99 } q37)
          (@Cash.Proof.leaf Real q3 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q9))
        have q48 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q43 q44) (Cash.Proof.left0 _ _ _ _ _ q45 q46) q47
        have q49 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
        have q50 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q37)
        have q51 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 p.r) q49 q50
        have q52 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q51 (@Point.pos K qi1 R p)
        have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨21, 0, 24⟩) (⟨21, 0, 24⟩) (@Cash.Proof.epsR ℝ q3 q37) rfl
        have q54 := Cash.Proof.hmul _ _ _ _ _ q52 (@Cash.Proof.hpos ℝ q3 (⟨21, 0, 24⟩) rfl) q53
        have q55 := Cash.Proof.mLeaf _ _ _ (⟨95, 0, 0⟩) (⟨1, 0, 99⟩) (⟨19, 0, 19⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
        have q56 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 95) q29 q55
        have q57 := Eq.trans (@Cash.Rules.div_rule ℝ q3 (Nat.cast 95) (10 ^ 2)) q56
        have q58 := Cash.Proof.mLeaf _ _ _ (⟨19, 0, 19⟩) (⟨1, 0, 0⟩) (⟨19, 0, 19⟩) (@Cash.Proof.epsL ℝ q3 q37) rfl
        have q59 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q3 95 2) q57) (@Cash.Proof.normAtom ℝ q3 p.r) q58
        have q60 := @Cash.Proof.cLeaf ℝ q3 q37 (⟨19, 0, 19⟩) (⟨0, 19, 19⟩) rfl
        have q61 := Cash.Proof.normSub _ _ _ _ _ q5 (Cash.Proof.normNeg _ _ _ q59 q60) (@Cash.Proof.ajs ℝ _ _ _)
        have q62 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q61 t
        have q63 := @Cash.Proof.aLeaf ℝ q3 q37 (⟨21, 0, 24⟩) (⟨0, 19, 19⟩) (⟨0, 11, 99⟩) rfl
        have q64 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 11, 99⟩ q37) (@Cash.Proof.leaf Real q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q9)
        have q65 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q54 q62 (Cash.Proof.right0 _ _ _ _ _ q63 q64)
        have q68 := fun (q1 : Not (@LT.lt Real Real.instLT (d (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2
          (nat_lit 2)))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 9) true
          (nat_lit 1)) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 1) true (nat_lit 2))) (@Point.r K qi1 R p)))) => have q42 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q41
          (@Cash.Proof.negLT ℝ _ _ _ q1) :); have q66 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hadd _ _ _ _ _ q20 q42 q48) q65 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
          (@Cash.Proof.cLeaf ℝ _ q37 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q9 _ _ rfl) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) q44) :); have q67 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q4 q66 q14 :); (Cash.Proof.hfalse q67 :)
        exact Classical.byContradiction q68)
     | (set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q2 := @Nat.instNeZeroSucc 2
        let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
        have q4 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
          (h (@OfNat.ofNat (Fin 3) 2 _))
        have q5 := @Cash.Proof.normAtom ℝ q3 (d (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 0))))
        have q6 := @Cash.Proof.normAtom ℝ q3 (d (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 1))))
        have q7 := @Cash.Proof.normAtom ℝ q3 (d (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 2))))
        have q8 := Cash.Proof.normAdd _ _ _ _ _ q6 q7 (@Cash.Proof.ajs ℝ _ _ _)
        let q9 := @Cash.Proof.pre Real q3 (d (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 0)))) (nat_lit 1)
          (@Cash.Proof.eps Real q3)
        let q10 := @Cash.Proof.pre Real q3 (d (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 2)))) (nat_lit 1)
          (@Cash.Proof.eps Real q3)
        let q11 := @Cash.Proof.pre Real q3 (d (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 1)))) (nat_lit 1)
          (@Cash.Proof.eps Real q3)
        have q12 := @Cash.Proof.ajs ℝ q3 (@Cash.Proof.leaf Real q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q9) (@Cash.Proof.node Real q3 (@Cash.Proof.leaf Real q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q10)
          (@Cash.Proof.leaf Real q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q11))
        have q13 := @Cash.Proof.cLeaf ℝ q3 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q14 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q15 := @Cash.Proof.cLeaf ℝ q3 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q16 := Cash.Proof.both _ _ _ _ _ _ _ q14 q15 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
        have q17 := Cash.Proof.both _ _ _ _ _ _ _ q16 q13 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
        have q18 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q5 q8 q12) q17
        have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 p.r) q18 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
        have q20 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q19 e
        have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
        have q22 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q3 10)
        have q23 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
        have q24 := Cash.Proof.mLeaf _ _ _ (⟨9, 0, 0⟩) (⟨1, 0, 9⟩) (⟨9, 0, 9⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
        have q25 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 9) (Cash.Proof.invConst _ _ _ q22 q23) q24
        have q26 := Eq.trans (@Cash.Rules.div_rule ℝ q3 (Nat.cast 9) (10 ^ 1)) q25
        have q27 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
        have q28 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
        have q29 := Cash.Proof.invConst _ _ _ (Cash.Proof.powDouble _ _ _ _ q22 q27) q28
        have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
        have q31 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 1) q29 q30
        have q32 := Eq.trans (@Cash.Rules.div_rule ℝ q3 (Nat.cast 1) (10 ^ 2)) q31
        have q33 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 99⟩) (⟨0, 1, 99⟩) rfl
        have q34 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q3 1 2) q32) q33
        have q35 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨9, 0, 9⟩) (⟨0, 1, 99⟩) (⟨89, 0, 99⟩) rfl
        have q36 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q3 9 1) q26) q34 q35
        let q37 := Cash.Proof.pre p.r 1 Cash.Proof.eps
        have q38 := Cash.Proof.mLeaf _ _ _ (⟨89, 0, 99⟩) (⟨1, 0, 0⟩) (⟨89, 0, 99⟩) (@Cash.Proof.epsL ℝ q3 q37) rfl
        have q39 := Cash.Proof.normMul _ _ _ _ _ q36 (@Cash.Proof.normAtom ℝ q3 p.r) q38
        have q40 := @Cash.Proof.cLeaf ℝ q3 q37 (⟨89, 0, 99⟩) (⟨0, 89, 99⟩) rfl
        have q41 := Cash.Proof.normSub _ _ _ _ _ q6 (Cash.Proof.normNeg _ _ _ q39 q40) (@Cash.Proof.aj ℝ _ _ _)
        have q43 := @Cash.Proof.cLeaf ℝ q3 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q44 := @Cash.Proof.azr ℝ q3 (@Cash.Proof.leaf Real q3 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q10)
        have q45 := @Cash.Proof.aLeaf ℝ q3 q37 (⟨1, 0, 0⟩) (⟨0, 89, 99⟩) (⟨11, 0, 99⟩) rfl
        have q46 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨11, 0, 99⟩ q37) (@Cash.Proof.leaf Real q3 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q9)
        have q47 := @Cash.Proof.aj ℝ q3 (@Cash.Proof.leaf Real q3 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q10) (@Cash.Proof.node Real q3 (@Cash.Proof.leaf Real q3 { p := nat_lit 11, n := nat_lit 0, d := nat_lit 99 } q37)
          (@Cash.Proof.leaf Real q3 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q9))
        have q48 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q43 q44) (Cash.Proof.left0 _ _ _ _ _ q45 q46) q47
        have q49 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
        have q50 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q37)
        have q51 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 p.r) q49 q50
        have q52 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q51 (@Point.pos K qi1 R p)
        have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨21, 0, 24⟩) (⟨21, 0, 24⟩) (@Cash.Proof.epsR ℝ q3 q37) rfl
        have q54 := Cash.Proof.hmul _ _ _ _ _ q52 (@Cash.Proof.hpos ℝ q3 (⟨21, 0, 24⟩) rfl) q53
        have q55 := Cash.Proof.mLeaf _ _ _ (⟨95, 0, 0⟩) (⟨1, 0, 99⟩) (⟨19, 0, 19⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
        have q56 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 95) q29 q55
        have q57 := Eq.trans (@Cash.Rules.div_rule ℝ q3 (Nat.cast 95) (10 ^ 2)) q56
        have q58 := Cash.Proof.mLeaf _ _ _ (⟨19, 0, 19⟩) (⟨1, 0, 0⟩) (⟨19, 0, 19⟩) (@Cash.Proof.epsL ℝ q3 q37) rfl
        have q59 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q3 95 2) q57) (@Cash.Proof.normAtom ℝ q3 p.r) q58
        have q60 := @Cash.Proof.cLeaf ℝ q3 q37 (⟨19, 0, 19⟩) (⟨0, 19, 19⟩) rfl
        have q61 := Cash.Proof.normSub _ _ _ _ _ q5 (Cash.Proof.normNeg _ _ _ q59 q60) (@Cash.Proof.ajs ℝ _ _ _)
        have q62 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q61 t
        have q63 := @Cash.Proof.aLeaf ℝ q3 q37 (⟨21, 0, 24⟩) (⟨0, 19, 19⟩) (⟨0, 11, 99⟩) rfl
        have q64 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 11, 99⟩ q37) (@Cash.Proof.leaf Real q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q9)
        have q65 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q54 q62 (Cash.Proof.right0 _ _ _ _ _ q63 q64)
        have q68 := fun (q1 : Not (@LT.lt Real Real.instLT (d (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2
          (nat_lit 1)))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 9) true
          (nat_lit 1)) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 1) true (nat_lit 2))) (@Point.r K qi1 R p)))) => have q42 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q41
          (@Cash.Proof.negLT ℝ _ _ _ q1) :); have q66 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hadd _ _ _ _ _ q20 q42 q48) q65 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
          (@Cash.Proof.cLeaf ℝ _ q37 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q9 _ _ rfl) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) q44) :); have q67 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q4 q66 q14 :); (Cash.Proof.hfalse q67 :)
        exact Classical.byContradiction q68)
     | (set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q2 := @Nat.instNeZeroSucc 2
        let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
        have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
        have q5 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q3 10)
        have q6 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
        have q7 := Cash.Proof.mLeaf _ _ _ (⟨9, 0, 0⟩) (⟨1, 0, 9⟩) (⟨9, 0, 9⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
        have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 9) (Cash.Proof.invConst _ _ _ q5 q6) q7
        have q9 := Eq.trans (@Cash.Rules.div_rule ℝ q3 (Nat.cast 9) (10 ^ 1)) q8
        have q10 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
        have q11 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
        have q12 := Cash.Proof.invConst _ _ _ (Cash.Proof.powDouble _ _ _ _ q5 q10) q11
        have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
        have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 1) q12 q13
        have q15 := Eq.trans (@Cash.Rules.div_rule ℝ q3 (Nat.cast 1) (10 ^ 2)) q14
        have q16 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨9, 0, 9⟩) (⟨1, 0, 99⟩) (⟨91, 0, 99⟩) rfl
        have q17 := Cash.Proof.normAdd _ _ _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q3 9 1) q9) (Eq.trans (@Cash.Rules.decimalNeg ℝ q3 1 2) q15) q16
        let q18 := Cash.Proof.pre p.r 1 Cash.Proof.eps
        have q19 := Cash.Proof.mLeaf _ _ _ (⟨91, 0, 99⟩) (⟨1, 0, 0⟩) (⟨91, 0, 99⟩) (@Cash.Proof.epsL ℝ q3 q18) rfl
        have q20 := Cash.Proof.normMul _ _ _ _ _ q17 (@Cash.Proof.normAtom ℝ q3 p.r) q19
        have q21 := @Cash.Proof.normAtom ℝ q3 (d (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 0))))
        let q22 := @Cash.Proof.pre Real q3 (d (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 0)))) (nat_lit 1)
          (@Cash.Proof.eps Real q3)
        have q23 := @Cash.Proof.cLeaf ℝ q3 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q24 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨91, 0, 99⟩ q18) (@Cash.Proof.leaf Real q3 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q22)
        have q25 := Cash.Proof.normSub _ _ _ _ _ q20 (Cash.Proof.normNeg _ _ _ q21 q23) q24
        have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
        have q28 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q18)
        have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 p.r) q27 q28
        have q30 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q29 (@Point.pos K qi1 R p)
        have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 24⟩) (⟨1, 0, 24⟩) (@Cash.Proof.epsR ℝ q3 q18) rfl
        have q32 := Cash.Proof.hmul _ _ _ _ _ q30 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 24⟩) rfl) q31
        have q33 := Cash.Proof.mLeaf _ _ _ (⟨95, 0, 0⟩) (⟨1, 0, 99⟩) (⟨19, 0, 19⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
        have q34 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 95) q12 q33
        have q35 := Eq.trans (@Cash.Rules.div_rule ℝ q3 (Nat.cast 95) (10 ^ 2)) q34
        have q36 := Cash.Proof.mLeaf _ _ _ (⟨19, 0, 19⟩) (⟨1, 0, 0⟩) (⟨19, 0, 19⟩) (@Cash.Proof.epsL ℝ q3 q18) rfl
        have q37 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q3 95 2) q35) (@Cash.Proof.normAtom ℝ q3 p.r) q36
        have q38 := @Cash.Proof.cLeaf ℝ q3 q18 (⟨19, 0, 19⟩) (⟨0, 19, 19⟩) rfl
        have q39 := Cash.Proof.normSub _ _ _ _ _ q21 (Cash.Proof.normNeg _ _ _ q37 q38) (@Cash.Proof.ajs ℝ _ _ _)
        have q40 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q39 t
        have q41 := @Cash.Proof.aLeaf ℝ q3 q18 (⟨1, 0, 24⟩) (⟨0, 19, 19⟩) (⟨0, 91, 99⟩) rfl
        have q42 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 91, 99⟩ q18) (@Cash.Proof.leaf Real q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q22)
        have q43 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q32 q40 (Cash.Proof.right0 _ _ _ _ _ q41 q42)
        have q45 := fun (q1 : Not (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OfScientific.ofScientific Real
          (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 9) true (nat_lit 1)) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 1) true (nat_lit 2))) (@Point.r K qi1 R p)) (d
          (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 0)))))) =>
          have q26 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q25 (@Cash.Proof.negLT ℝ _ _ _ q1) :); have q44 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q26 q43 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
          (@Cash.Proof.cLeaf ℝ _ q18 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q22 _ _ rfl) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q44 :)
        exact Classical.byContradiction q45))

end tri

/-- Slicing all three slots. -/
def diced (i : Trio R.I) (X : Trio R.A) : Trio R.A :=
  fun j => R.slice (i j) (X j)

namespace tri

variable {X : Trio R.A} {i : Trio R.I}

lemma locate0 (hx : ∀ j, R.Pos (X j))
    (hne : tri n p (diced i X) ≠ 0) :
    ∃ a, 0 ≤ a ∧ R.At (i 0) a := by
  let Y := diced i X
  refine input (hx 0) ?_ (rate n p Y) hne ?_
  · intro e
    change Y 0 = 0 at e
    exact hne (by rw [← tray_eq n p Y,e]; exact (lin1 n p _ _).zero)
  intro c hc
  have z (j) : R.Pos (Y j) := (hx j).slice _
  simpa only [Trio.total,tray0,tray1,tray2,add_zero] using
    ge n p (X := Y) (d := tray c 0 0) (three hc (z 1) (z 2))

lemma locate (hx : ∀ j, R.Pos (X j)) (hne : tri n p (diced i X) ≠ 0) (j) :
    ∃ a, 0 ≤ a ∧ R.At (i j) a := by
  have e := locate0 (X := X.shift j) (i := i.shift j) n p (fun _ => hx _)
    (by change tri n p ((diced i X).shift j) ≠ 0; rwa [shift])
  simpa [Trio.shift] using e

/-- Fractions constraint for a contributing triple of slices. -/
lemma shape (hx : ∀ j, R.Pos (X j)) (hne : tri n p (diced i X) ≠ 0) :
    ∃ t, Interior t ∧ ∀ j, R.At (i j) (t j * p.r) := by
  choose d hd hi using locate n p hx hne
  let Y := diced i X
  have hy j : R.Rate (d j) (Y j) := hi j _
  have e := (graded n p hy).unique (rate n p _) hne
  refine ⟨fun j => d j / p.r,⟨?_,?_,?_⟩,fun j => ?_⟩
  · exact fun j => div_nonneg (hd j) p.pos.le
  · intro j
    rw [div_le_iff₀ p.pos]
    by_contra! h
    apply hne
    rw [← shift n p Y j]
    exact exclude (d := Trio.shift j d) n p (fun _ => hy _) (fun _ => hd _)
      (by rwa [Trio.total_shift]) (by simpa [Trio.shift])
  · unfold Trio.total
    dsimp only
    rw [← add_div,← add_div]
    exact (div_eq_one_iff_eq p.pos.ne').mpr e
  · rw [div_mul_cancel₀ _ p.pos.ne']; exact hi _

end tri

/-- A triple slice expansion, nested as leftmost index first. -/
def Triple (R : Stage K) (d : Trio R.I → R.A) (x : R.A) :=
  ∃ g, ∃ h : R.I → _, R.Tot g x ∧ (∀ i, R.Tot (h i) (g i)) ∧
    ∀ i j, R.Tot (fun k => d (tray i j k)) (h i j)

lemma tri.triple (X : Trio R.A) :
    R.Triple (fun i => tri n p (diced i X)) (tri n p X) :=
  ⟨_, (fun i j => tri n p (tray (R.slice i (X 0)) (R.slice j (X 1)) (X 2))),
    (lin1 n p (X 1) (X 2)).tot (R.slices (X 0)),
    fun _ => (lin2 n p _ _).tot (R.slices (X 1)),
    fun i j => (lin3 n p (R.slice i (X 0)) (R.slice j (X 1))).tot (R.slices (X 2))⟩

namespace Triple

variable {d d' : Trio R.I → R.A} {x y : R.A}

lemma port (hx : R.Triple d x) {P : R.Port} (h : ∀ i, P (d i)) : P x := by
  obtain ⟨_,_,a,b,c⟩ := hx
  exact a.port fun i => (b i).port fun j => (c i j).port fun _ => h _

lemma map (hx : R.Triple d x) {f} (hf : R.Regular f) :
    R.Triple (fun i => f (d i)) (f x) := by
  obtain ⟨_,g,a,b,c⟩ := hx
  exact ⟨_, (fun i j => f (g i j)), hf a, fun i => hf (b i), fun i j => hf (c i j)⟩

lemma sub (hx : R.Triple d x) (hy : R.Triple d' y) :
    R.Triple (fun i => d i - d' i) (x-y) := by
  obtain ⟨_,g,a,b,c⟩ := hx
  obtain ⟨_,g',u,v,w⟩ := hy
  exact ⟨_,g-g',a.sub u,fun i => (b i).sub (v i),fun i j => (c i j).sub (w i j)⟩

end Triple
end Stage

namespace Watch

variable {Ω : Type} (w : Watch K Ω) (n : ℕ) (p : w.R.Point)

abbrev triple (X : Trio (Ω → K)) : Trio w.R.A := fun j => w.e (X j)

abbrev tri (X : Trio (Ω → K)) := Stage.tri n p (w.triple X)

lemma tri_shift (X : Trio (Ω → K)) (j) : w.tri n p (X.shift j) = w.tri n p X :=
  Stage.tri.shift n p (w.triple X) j

lemma tri_eta (X : Trio (Ω → K)) : w.tri n p (tray (X 0) (X 1) (X 2)) = w.tri n p X := rfl

lemma tri_tray (x y z) :
    w.tri n p (tray x y z) = Stage.tri n p (tray (w.e x) (w.e y) (w.e z)) := rfl

variable {I : Type*} [Fintype I]

lemma tri_sum1 {x : I → Ω → K} {a} (e : ∑ i, x i = a) (y z) :
    ∑ i, w.tri n p (tray (x i) y z) = w.tri n p (tray a y z) := by
  simp only [tri_tray, ← e, map_sum]
  exact ((Stage.tri.lin1 n p (w.e y) (w.e z)).sum _ (fun i => w.e (x i))).symm

lemma tri_sum2 {y : I → Ω → K} {a} (e : ∑ i, y i = a) (x z) :
    ∑ i, w.tri n p (tray x (y i) z) = w.tri n p (tray x a z) := by
  simp only [tri_tray, ← e, map_sum]
  exact ((Stage.tri.lin2 n p (w.e x) (w.e z)).sum _ (fun i => w.e (y i))).symm

lemma tri_sum3 {z : I → Ω → K} {a} (e : ∑ i, z i = a) (x y) :
    ∑ i, w.tri n p (tray x y (z i)) = w.tri n p (tray x y a) := by
  simp only [tri_tray, ← e, map_sum]
  exact ((Stage.tri.lin3 n p (w.e x) (w.e y)).sum _ (fun i => w.e (z i))).symm

lemma tri_sum {J : Type*} [Fintype J] {X : Trio (Ω → K)}
    {x y : I → Ω → K} {z : I → I → J → Ω → K}
    (ex : ∑ i, x i = X 0) (ey : ∑ i, y i = X 1) (ez : ∀ i j, ∑ k, z i j k = X 2) :
    ∑ a : I × I × J, w.tri n p (tray (x a.1) (y a.2.1) (z a.1 a.2.1 a.2.2)) =
      w.tri n p X := by
  simp only [Fintype.sum_prod_type,w.tri_sum3 n p (ez _ _),
    w.tri_sum2 n p ey,w.tri_sum1 n p ex,tri_eta]

end Watch
end OAI.NumberTheory.RankCircuits.Sharp
