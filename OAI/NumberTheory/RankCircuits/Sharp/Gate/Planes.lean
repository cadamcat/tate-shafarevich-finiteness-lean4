-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Tripods
public import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Spectrum Set Scene
open scoped RealInnerProductSpace

variable {S : Scene} {F G : Frame S} {K : Type} {A : Type*} [CommRing K] [CommRing A] [Algebra K A]

/-- Normal direction for a halfspace. -/
structure Normal (S : Scene) where
  f : Frame S
  v : f.M
  ne : v ≠ 0

namespace Normal

instance : Neg (Normal S) := ⟨fun n => ⟨_, -n.v, neg_ne_zero.mpr n.ne⟩⟩
lemma neg_def (n : Normal S) : -n = ⟨_, -n.v, neg_ne_zero.mpr n.ne⟩ := rfl

instance : InvolutiveNeg (Normal S) where
  neg_neg n := by simp [neg_def]

/-- Halfspace coordinate label. -/
def site (n : Normal S) := n.f.site n.v

/-- Agreement of both sites permits changing frames to take a cut. -/
def Same (n m : Normal S) := n.site = m.site ∧ (-n).site = (-m).site

lemma Same.symm {n m : Normal S} (h : Same n m) : Same m n :=
  ⟨h.1.symm,h.2.symm⟩

lemma Same.neg {n m : Normal S} (h : Same n m) : Same (-n) (-m) :=
  ⟨h.2, by simpa only [neg_neg] using h.1⟩

def horiz (F : Frame S) : Normal S :=
  ⟨F, F.H, fun e => one_ne_zero (α := ℝ) (congrArg (·.fst) e)⟩

lemma horiz_same (F G : Frame S) : Same (horiz F) (horiz G) := by
  constructor <;>
    simp [neg_def, site,horiz, Frame.site,Apt.site,Frame.H,up]



lemma inner_xy (r : ℝ) (x : F.E) (k : F.M) :
    ⟪xy r x, k⟫ = r * k.fst + ⟪x, k.snd⟫ := by
  rw [WithLp.prod_inner_apply]
  simp [mul_comm]

lemma inner_horiz (k : F.M) : ⟪F.H, k⟫ = k.fst := by
  simpa only [one_mul,inner_zero_left,add_zero] using! inner_xy 1 0 k

variable (p : Action S K A)

def cut (n : Normal S) (p : Action S K A) (c : ℝ) := p.e n.f (half n.v c)

lemma valid (n : Normal S) {c : ℝ} (hc : c ≠ 0) :
    IsCut univ n.v c :=
  ⟨.univ,n.ne,fun _ => hc⟩

lemma split (n : Normal S) {c : ℝ} (hc : c ≠ 0) (x : A) :
    n.cut p c x + (-n).cut p (-c) x = x := by
  simpa only [univ_inter,p.univ] using! p.cut _ (n.valid hc) x

lemma Same.cut_eq {n m : Normal S} (h : Same n m) {c : ℝ} (hc : c ≠ 0) :
    n.cut p c = m.cut p c := by
  apply LinearMap.ext
  intro x
  simpa only [univ_inter] using!
    p.cross_eq (.cut .univ (n.valid hc) (m.valid hc) h.1 (fun _ => h.2)) x

lemma comm (n m : Normal S) (e : n.f = m.f) {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) :
    Function.Commute (n.cut p c) (m.cut p d) := by
  cases n; cases m; cases e
  intro x
  unfold cut
  rw [p.inter _ (isCell_half _ hc) (isCell_half _ hd),
    p.inter _ (isCell_half _ hd) (isCell_half _ hc), inter_comm]

end Normal

/-- Supported on a halfspace. -/
structure Below (n : Normal S) (p : Action S K A) (c : ℝ) (x : A) : Prop where
  ne : c ≠ 0
  eq : n.cut p c x = x

variable {p : Action S K A} {n m : Normal S} {c d : ℝ} {x y : A}

lemma Normal.below (n : Normal S) (p : Action S K A) (hc : c ≠ 0) (x : A) :
    Below n p c (n.cut p c x) :=
  ⟨hc,p.idempotent _ (isCell_half _ hc) x⟩

namespace Below


lemma map (h : Below n p c x) (f : A → A) (hf : Function.Commute (n.cut p c) f) :
    Below n p c (f x) :=
  ⟨h.ne, by rw [hf x,h.eq]⟩

lemma cross (h : Below n p c x) (e : n.site = m.site) : Below m p c x := by
  have t := Tandem.cut (both := false) .univ (n.valid h.ne) (m.valid h.ne) e (by simp)
  simp only [univ_inter] at t
  exact ⟨h.ne,p.cross t h.eq⟩

lemma mono (h : Below n p c x) (hc : c ≤ d) (hd : d ≠ 0) : Below n p d x := by
  refine ⟨hd,?_⟩
  rw [← h.eq]
  unfold Normal.cut
  rw [p.inter _ (isCell_half _ hd) (isCell_half _ h.ne),
    inter_eq_right.mpr ?_]
  exact fun _ a => lt_of_lt_of_le a hc

lemma zero_cut (h : Below n p c x) : (-n).cut p (-c) x = 0 := by
  simpa only [h.eq,add_eq_left] using n.split p h.ne x

lemma zero (h : Below n p c x) (h' : Below (-n) p d x) (e : c + d ≤ 0) : x = 0 :=
  (h'.mono (show d ≤ -c by (set_option backward.isDefEq.respectTransparency false in
                            let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                            have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre d 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre c 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q5 := Cash.Proof.both _ _ _ _ _ _ _ q3 q4 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                            have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ c d _ _ _ (@Cash.Proof.normAtom ℝ _ c) (@Cash.Proof.normAtom ℝ _ d) (@Cash.Proof.ajs ℝ _ _ _)) q5
                            have q7 := @Cash.Proof.azl ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps)))
                            have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q6 q7
                            have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 c) q4
                            have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre c 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q11 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps))
                            have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 d) (Cash.Proof.normNeg _ _ _ q9 q10) q11
                            have q14 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre d 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q15 := Cash.Proof.both _ _ _ _ _ _ _ q14 q10 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                            have q17 := fun (q1 : ¬d ≤ -c) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :); have q16 := (Cash.Proof.hadd _ _ _ _ _
                              (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 e) q13 q15 :); (Cash.Proof.hfalse q16 :)
                            exact Classical.byContradiction q17)) (neg_ne_zero.mpr h.ne)).eq.symm.trans h.zero_cut

lemma mul (h : Below n p c x) (g : Below n p d y) {b : ℝ} (hb : c+d ≤ b) (h0 : b ≠ 0) :
    Below n p b (x*y) := by
  refine ⟨h0,p.mul _ (isCell_half _ h.ne) (isCell_half _ g.ne) (isCell_half _ h0) ?_ h.eq g.eq⟩
  rintro _ ⟨k,hk,j,hj,rfl⟩
  simp only [mem_half,inner_add_right] at hk hj ⊢
  exact (add_lt_add hk hj).trans_le hb

/-- Change direction. -/
lemma mix {v w z : F.M} {hv : v ≠ 0} {hw : w ≠ 0} {hz : z ≠ 0}
    (h : Below ⟨F,v,hv⟩ p c x) (g : Below ⟨F,w,hw⟩ p d x) {b : ℝ} (hb : b ≠ 0)
    (hm : ∀ k, ⟪v,k⟫ < c → ⟪w,k⟫ < d → ⟪z,k⟫ < b) :
    Below ⟨F,z,hz⟩ p b x := by
  have h₁ := isCell_half v h.ne
  have h₂ := isCell_half w g.ne
  have e : p.e F (half v c ∩ half w d) x = x :=
    (p.inter F h₁ h₂ x).symm.trans ((congrArg _ g.eq).trans h.eq)
  refine ⟨hb, ?_⟩
  change p.e F (half z b) x = x
  rw [← e,p.inter F (isCell_half _ hb) (h₁.inter h₂),inter_eq_right.mpr ?_]
  exact fun k hk => hm k hk.1 hk.2

end Below

/-- Support below (nonstrict, closure sense). -/
def Ceiling (n : Normal S) (p : Action S K A) (c : ℝ) (x : A) :=
  ∀ ⦃d : ℝ⦄, c < d → d ≠ 0 → Below n p d x

lemma Below.closure (h : Below n p c x) : Ceiling n p c x :=
  fun _ hd => h.mono hd.le

lemma nonzero_between (h : c < d) : ∃ t, c < t ∧ t < d ∧ t ≠ 0 := by
  obtain ⟨t,ht,h'⟩ := exists_between h
  by_cases e : t = 0
  · obtain ⟨s,hs,hs'⟩ := exists_between h'
    exact ⟨s,ht.trans hs,hs',by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                 have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q3
                                 have q5 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
                                 have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q4 q5
                                 have q7 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre t 1 Cash.Proof.eps)
                                 have q8 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q7 rfl
                                 have q9 := Cash.Proof.heqMul _ _ _ (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q6 e) q8
                                 have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre s 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 s) q10
                                 have q12 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s 1 Cash.Proof.eps))
                                 have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q11 q12
                                 have q15 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre s 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q16 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
                                 have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ s t _ _ _ (@Cash.Proof.normAtom ℝ q2 s) q4 (@Cash.Proof.ajs ℝ _ _ _)) hs
                                 have q20 := fun (q1 : ¬s ≠ 0) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q13 (Classical.byContradiction q1) :); have q18 := (Cash.Proof.hadd _ _ _ _ _ q14 q17
                                   (Cash.Proof.right1 _ _ _ _ _ q15 q16) :); have q19 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q9 q18 q3 :); (Cash.Proof.hfalse q19 :)
                                 exact Classical.byContradiction q20)⟩
  exact ⟨t,ht,h',e⟩

namespace Ceiling

lemma mono (h : Ceiling n p c x) (hc : c ≤ d) : Ceiling n p d x :=
  fun _ h' => h (hc.trans_lt h')

lemma zero (h : Ceiling n p c x) (g : Ceiling (-n) p d x) (e : c + d < 0) : x = 0 := by
  obtain ⟨t,h₁,h₂,ht⟩ := nonzero_between (show c < -d by (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                          have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre d 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 d) q3
                                                          have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre d 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q6 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps))
                                                          have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 c) (Cash.Proof.normNeg _ _ _ q4 q5) q6
                                                          have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre c 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q10 := Cash.Proof.both _ _ _ _ _ _ _ q9 q3 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                          have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ c d _ _ _ (@Cash.Proof.normAtom ℝ q2 c) (@Cash.Proof.normAtom ℝ q2 d) q6) q10
                                                          have q12 := @Cash.Proof.azl ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps)))
                                                          have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q11 q12
                                                          have q14 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 e
                                                          have q16 := fun (q1 : ¬c < -d) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (Cash.Proof.negLT _ _ _ q1) :);
                                                            (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q8 q14 q10) :)
                                                          exact Classical.byContradiction q16))
  exact (h h₁ ht).zero (g (show d < -t by (set_option backward.isDefEq.respectTransparency false in
                                           let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                           have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q3
                                           have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q6 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
                                           have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 d) (Cash.Proof.normNeg _ _ _ q4 q5) q6
                                           have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre d 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 d) q9
                                           have q11 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
                                           have q12 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q10 q4 q11) h₂
                                           have q13 := Cash.Proof.both _ _ _ _ _ _ _ q9 q3 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                           have q15 := fun (q1 : ¬d < -t) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (Cash.Proof.negLT _ _ _ q1) :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q8 q12 q13) :)
                                           exact Classical.byContradiction q15)) (neg_ne_zero.mpr ht)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                            let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                                            have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                            have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q3
                                                                                                            have q5 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q4 q3
                                                                                                            have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                                            have q7 := Cash.Proof.normSub _ _ _ _ _ q5 q6 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                                            have q10 := fun (q1 : ¬t + -t ≤ 0) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 (Cash.Proof.negLE _ _ _ q1) :);
                                                                                                              have q9 := (Cash.Proof.hadd _ _ _ _ _ q8 (@Cash.Proof.hz ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z) :); (Cash.Proof.hfalse q9 :)
                                                                                                            exact Classical.byContradiction q10))

lemma one : Ceiling n p 0 1 :=
  fun _ hd hd0 => ⟨hd0,p.one _ (isCell_half _ hd0) (by rw [mem_half,inner_zero_right]; exact hd)⟩

lemma cross (h : Ceiling n p c x) (e : n.site = m.site) : Ceiling m p c x :=
  fun _ h' h0 => (h h' h0).cross e

lemma mul (h : Ceiling n p c x) (g : Ceiling n p d y) : Ceiling n p (c+d) (x*y) := by
  intro b hb hb'
  obtain ⟨t,ht,ht',h0⟩ := nonzero_between (show c < b - d by (set_option backward.isDefEq.respectTransparency false in
                                                              let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                              have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre d 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q5 := Cash.Proof.both _ _ _ _ _ _ _ q3 q4 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                              have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ b d _ _ _ (@Cash.Proof.normAtom ℝ _ b) (@Cash.Proof.normNeg ℝ _ d _ _ (@Cash.Proof.normAtom ℝ _ d)
                                                                (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) q5
                                                              have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 c) q6 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                              have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre c 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre d 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q11 := Cash.Proof.both _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                              have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ c d _ _ _ (@Cash.Proof.normAtom ℝ q2 c) (@Cash.Proof.normAtom ℝ _ d) (@Cash.Proof.aj ℝ _ _ _)) q11
                                                              have q13 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps))
                                                                (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps)))
                                                              have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q12 q13
                                                              have q15 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q14 hb
                                                              have q17 := fun (q1 : ¬c < b - d) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (Cash.Proof.negLT _ _ _ q1) :); have q16 := (Cash.Proof.hadd _ _ _ _ _ q8 q15
                                                                (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q11 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q16 :)
                                                              exact Classical.byContradiction q17))
  obtain ⟨s,hs,hs',h0'⟩ := nonzero_between (show d < b - t by (set_option backward.isDefEq.respectTransparency false in
                                                               let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                               have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q5 := Cash.Proof.both _ _ _ _ _ _ _ q3 q4 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                               have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ b t _ _ _ (@Cash.Proof.normAtom ℝ _ b) (@Cash.Proof.normNeg ℝ _ t _ _ (@Cash.Proof.normAtom ℝ _ t)
                                                                 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) q5
                                                               have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 d) q6 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                               have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q9
                                                               have q11 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre d 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 d) q11
                                                               have q13 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps))
                                                               have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q12 q13
                                                               have q15 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
                                                               have q16 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)))
                                                                 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
                                                               have q17 := Cash.Proof.normSub _ _ _ _ _ q14 q10 (Cash.Proof.left0 _ _ _ _ _ q15 q16)
                                                               have q18 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q17 ht'
                                                               have q20 := fun (q1 : ¬d < b - t) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (Cash.Proof.negLT _ _ _ q1) :); have q19 := (Cash.Proof.hadd _ _ _ _ _ q8 q18
                                                                 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q11 q9 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                                 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q19 :)
                                                               exact Classical.byContradiction q20))
  exact (h ht h0).mul (g hs h0') (by (set_option backward.isDefEq.respectTransparency false in
                                      let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                      have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre s 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 s) q3
                                      have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q5
                                      have q7 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
                                      have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q6 q7
                                      have q9 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s 1 Cash.Proof.eps))
                                      have q10 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))) (Cash.Proof.leaf
                                        ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
                                      have q11 := Cash.Proof.normSub _ _ _ _ _ q8 q4 (Cash.Proof.left0 _ _ _ _ _ q9 q10)
                                      have q12 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 hs'
                                      have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q13
                                      have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ t s _ _ _ (@Cash.Proof.normAtom ℝ q2 t) (@Cash.Proof.normAtom ℝ q2 s) (@Cash.Proof.ajs ℝ _ _ _)) q14 (@Cash.Proof.aj ℝ _ _ _)
                                      have q18 := fun (q1 : ¬t + s ≤ b) => have q16 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q15 (Cash.Proof.negLE _ _ _ q1) :); have q17 := (Cash.Proof.hadd _ _ _ _ _ q12 q16
                                        (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) q13 (@Cash.Proof.azl ℝ _ _)) :);
                                        (Cash.Proof.hfalse q17 :)
                                      exact Classical.byContradiction q18)) hb'

set_option maxHeartbeats 4000000 in
/-- Add a nonnegative multiple of another bound. -/
lemma mix {v w z : F.M} {hv : v ≠ 0} {hw : w ≠ 0} {hz : z ≠ 0}
    (h : Ceiling ⟨F,v,hv⟩ p c x) (g : Ceiling ⟨F,w,hw⟩ p d x)
    {t : ℝ} (ht : 0 ≤ t) (m : ∀ k, ⟪z,k⟫ = ⟪v,k⟫ + t*⟪w,k⟫) :
    Ceiling ⟨F,z,hz⟩ p (c+t*d) x := by
  intro b hb hb'
  obtain ⟨a,ha,ha',ha0⟩ := nonzero_between (show c < b - t*d by (set_option backward.isDefEq.respectTransparency false in
                                                                 let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                 have q3 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre d 1 Cash.Proof.eps)
                                                                 have q4 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 q3) rfl
                                                                 have q5 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) (@Cash.Proof.normAtom ℝ q2 d) q4
                                                                 have q6 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 (Cash.Proof.pre d 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) (Cash.Proof.normNeg _ _ _ q5 q6) (@Cash.Proof.ajs ℝ _ _ _)
                                                                 have q8 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 (Cash.Proof.pre d 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have q10 := Cash.Proof.both _ _ _ _ _ _ _ q8 q9 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                 have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 c) (Cash.Proof.normNeg _ _ _ q7 q10) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
                                                                   (@Cash.Proof.aj ℝ _ _ _))
                                                                 have q13 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 c) q5 (@Cash.Proof.ajs ℝ _ _ _)
                                                                 have q14 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre c 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have q15 := Cash.Proof.both _ _ _ _ _ _ _ q6 q14 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                 have q16 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps))
                                                                 have q17 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 (Cash.Proof.pre d 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                   (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps)))
                                                                 have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) (Cash.Proof.normNeg _ _ _ q13 q15) (Cash.Proof.right1 _ _ _ _ _ q16 q17)
                                                                 have q19 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 hb
                                                                 have q21 := fun (q1 : ¬c < b - t * d) => have q12 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 (Cash.Proof.negLT _ _ _ q1) :);
                                                                   have q20 := (Cash.Proof.hadd _ _ _ _ _ q12 q19 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q6 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q14
                                                                   (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q20 :)
                                                                 exact Classical.byContradiction q21))
  obtain ⟨s,hs,hs',hs0⟩ :=
    nonzero_between (show d < (b - a + d) / (t+1) by (set_option backward.isDefEq.respectTransparency false in
                                                      let q2 := t + 1
                                                      let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                      have q5 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      let q6 := Cash.Proof.pre t 1 Cash.Proof.eps
                                                      have q7 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q8 := Cash.Proof.both _ _ _ _ _ _ _ q5 q7 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                      have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ t _ _ _ _ (@Cash.Proof.normAtom ℝ _ t) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q8
                                                      let q10 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                                                      have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q9 (@Cash.Proof.azl ℝ q4 q10)
                                                      have q13 := fun (q3 : q2 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q11 q3
                                                      let q15 := q2⁻¹
                                                      let q16 := Cash.Proof.pre q15 1 Cash.Proof.eps
                                                      have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q16) rfl
                                                      have q18 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q16)
                                                      have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
                                                      let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
                                                      let q21 := Cash.Proof.pre t 1 q16
                                                      let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
                                                      have q23 := Cash.Proof.mulL _ _ _ _ _ _ q17 q19 (@Cash.Proof.ajs ℝ q4 q20 q22)
                                                      have q24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ t _ _ _ _ (@Cash.Proof.normAtom ℝ _ t) (@Cash.Proof.normOne ℝ q4) (@Cash.Proof.ajs ℝ _ _ _))
                                                        (@Cash.Proof.normAtom ℝ q4 q15) q23
                                                      have q25 := @Cash.Proof.cLeaf ℝ q4 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q26 := @Cash.Proof.cLeaf ℝ q4 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      let q27 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
                                                      have q28 := @Cash.Proof.both ℝ _ q22 q20 (Cash.Proof.leaf ⟨0, 1, 0⟩ q21) q27 Cash.Proof.z Cash.Proof.z Cash.Proof.z q25 q26 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                      have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (Cash.Proof.normNeg _ _ _ q24 q28) (@Cash.Proof.right0 ℝ _ _ q27 _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                                        (@Cash.Proof.aj ℝ _ _ q27))
                                                      have q31 := fun (q14 : q2 * q15 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q29 q14
                                                      have q32 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 q2))
                                                      have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                      have q35 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                                                      have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 t) q34 q35
                                                      have q37 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q36 ht
                                                      have q38 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                                                      have q39 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) q37 q38
                                                      have q40 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q41 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q42 := Cash.Proof.both _ _ _ _ _ _ _ q40 q41 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                      have q44 := fun (q33 : Cash.Proof.Holds Cash.Proof.Kind.eq q10) => have q43 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q33 q39 q42 :); (Cash.Proof.hfalse q43 :)
                                                      have q45 := Or.resolve_left (Or.imp q13 q31 (And.right (And.right q32))) q44
                                                      have q46 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre b 1 Cash.Proof.eps)
                                                      have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
                                                      have q48 := @Cash.Proof.preR ℝ _ b q21 Cash.Proof.eps q21 1 (@Cash.Proof.epsR ℝ q4 q21)
                                                      have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q48 (@Eq.refl Bool true)
                                                      let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)
                                                      let q51 := Cash.Proof.pre b 1 q21
                                                      let q52 := Cash.Proof.leaf ⟨0, 1, 0⟩ q51
                                                      have q53 := Cash.Proof.mulL _ _ _ _ _ _ q47 q49 (@Cash.Proof.ajs ℝ q4 q50 q52)
                                                      have q54 := Cash.Proof.preR b _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q16)
                                                      have q55 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q54 rfl
                                                      let q56 := Cash.Proof.pre b 1 q16
                                                      let q57 := Cash.Proof.leaf ⟨0, 1, 0⟩ q56
                                                      have q58 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node q52 q50) q57
                                                      have q59 := Cash.Proof.heqMul _ _ _ q45 (Cash.Proof.mulL _ _ _ _ _ _ q53 q55 q58)
                                                      let q60 := Cash.Proof.pre a 1 Cash.Proof.eps
                                                      have q61 := @Cash.Proof.cLeaf ℝ q4 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q62 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 a) q61
                                                      let q63 := Cash.Proof.leaf ⟨0, 1, 0⟩ q60
                                                      have q64 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b) q62 (@Cash.Proof.ajs ℝ q4 q50 q63)
                                                      let q65 := Cash.Proof.pre d 1 Cash.Proof.eps
                                                      let q66 := Cash.Proof.leaf ⟨1, 0, 0⟩ q65
                                                      have q67 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q66 q63) q50
                                                      have q68 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q63 q66) q67
                                                      have q69 := Cash.Proof.normAdd _ _ _ _ _ q64 (@Cash.Proof.normAtom ℝ q4 d) q68
                                                      have q70 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q16)
                                                      have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 rfl
                                                      have q72 := Cash.Proof.preL d _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q16)
                                                      have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 rfl
                                                      have q74 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q16)
                                                      have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q74 rfl
                                                      let q76 := Cash.Proof.pre d 1 q16
                                                      let q77 := Cash.Proof.leaf ⟨1, 0, 0⟩ q76
                                                      let q78 := Cash.Proof.pre a 1 q16
                                                      let q79 := Cash.Proof.leaf ⟨0, 1, 0⟩ q78
                                                      have q80 := Cash.Proof.mulL _ _ _ _ _ _ q73 q75 (@Cash.Proof.ajs ℝ q4 q77 q79)
                                                      let q81 := Cash.Proof.leaf ⟨1, 0, 0⟩ q56
                                                      have q82 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node q79 q77) q81
                                                      have q83 := Cash.Proof.normMul _ _ _ _ _ q69 (@Cash.Proof.normAtom ℝ q4 q15) (Cash.Proof.mulL _ _ _ _ _ _ q80 q71 q82)
                                                      have q84 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (b - a + d) q2) q83
                                                      have q85 := @Cash.Proof.cLeaf ℝ q4 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q86 := @Cash.Proof.cLeaf ℝ q4 q78 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q87 := @Cash.Proof.cLeaf ℝ q4 q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      let q88 := Cash.Proof.leaf ⟨1, 0, 0⟩ q78
                                                      let q89 := Cash.Proof.leaf ⟨0, 1, 0⟩ q76
                                                      have q90 := @Cash.Proof.both ℝ _ q79 q77 q88 q89 Cash.Proof.z Cash.Proof.z Cash.Proof.z q86 q87 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                      have q91 := Cash.Proof.both _ _ _ _ _ _ _ q85 q90 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                      have q92 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 d) (Cash.Proof.normNeg _ _ _ q84 q91) (@Cash.Proof.right0 ℝ _ q57 _ q66 _ _ (@Cash.Proof.aj ℝ _ q66 q57)
                                                        (@Cash.Proof.aj ℝ _ _ _))
                                                      have q94 := Cash.Proof.preR d _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q6)
                                                      have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q94 rfl
                                                      have q96 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 t) (@Cash.Proof.normAtom ℝ q4 d) q95
                                                      have q97 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre d 1 q6) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q98 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b) (Cash.Proof.normNeg _ _ _ q96 q97) (@Cash.Proof.ajs ℝ _ q50 _)
                                                      have q99 := Cash.Proof.normSub _ _ _ _ _ q98 q62 (@Cash.Proof.ajs ℝ _ _ q63)
                                                      have q100 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q99 ha'
                                                      have q102 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                      have q103 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q15) q102 (@Cash.Proof.azr ℝ q4 q20)
                                                      have q105 := fun (q101 : 0 < q15) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q103 q101
                                                      have q108 := fun (q106 : q2 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 q106
                                                      have q111 := fun (q109 : Cash.Proof.Holds Cash.Proof.Kind.ge q10) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q10 _ _ q109 q39 q42)
                                                      have q112 := Or.resolve_right (Or.imp q105 q108 (And.left q32)) q111
                                                      have q113 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL d _ _ _ 1 q18) rfl
                                                      let q114 := Cash.Proof.pre d 1 q21
                                                      let q115 := Cash.Proof.leaf ⟨0, 1, 0⟩ q114
                                                      have q116 := Cash.Proof.mulL _ _ _ _ _ _ q113 q71 (@Cash.Proof.aj ℝ q4 q115 q81)
                                                      have q117 := @Cash.Proof.ajs ℝ q4 q79 (Cash.Proof.node q115 q81)
                                                      have q118 := Cash.Proof.hmul _ _ _ _ _ q100 q112 (Cash.Proof.mulL _ _ _ _ _ _ q75 q116 q117)
                                                      have q119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q65) rfl
                                                      have q120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 q60) rfl
                                                      have q121 := Cash.Proof.mulR _ _ _ _ _ _ q119 q120 (@Cash.Proof.aj ℝ q4 q66 q63)
                                                      have q122 := Cash.Proof.preR d _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q21)
                                                      have q123 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q122 rfl
                                                      have q124 := Cash.Proof.preR a _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q21)
                                                      have q125 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q124 rfl
                                                      let q126 := Cash.Proof.pre a 1 q21
                                                      let q127 := Cash.Proof.leaf ⟨1, 0, 0⟩ q126
                                                      have q128 := Cash.Proof.mulR _ _ _ _ _ _ q123 q125 (@Cash.Proof.ajs ℝ q4 q115 q127)
                                                      let q129 := Cash.Proof.node q127 q66
                                                      have q130 := @Cash.Proof.aj ℝ q4 q129 (Cash.Proof.node q115 q63)
                                                      have q131 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q66 q127) (@Cash.Proof.ajs ℝ q4 q63 q115) q130
                                                      have q132 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q121 q128 q131) q53 (@Cash.Proof.aj ℝ _ _ _)
                                                      have q133 := Cash.Proof.preR d _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q16)
                                                      have q134 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q133 rfl
                                                      have q135 := Cash.Proof.preR a _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q16)
                                                      have q136 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q135 rfl
                                                      let q137 := Cash.Proof.node q88 q89
                                                      have q138 := @Cash.Proof.mulR ℝ _ q66 q63 q27 q89 q88 q137 q134 q136 (@Cash.Proof.ajs ℝ q4 q89 q88)
                                                      have q139 := Cash.Proof.mulR _ _ _ _ _ _ q138 q55 (@Cash.Proof.ajs ℝ q4 q137 q57)
                                                      let q140 := Cash.Proof.node q63 q57
                                                      have q141 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q63 q57) (@Cash.Proof.aj ℝ q4 q115 q140)
                                                      let q142 := Cash.Proof.node q115 q140
                                                      have q143 := Cash.Proof.left1 _ _ _ _ _ q141 (@Cash.Proof.aj ℝ q4 q129 q142)
                                                      let q144 := Cash.Proof.node q52 q88
                                                      let q145 := Cash.Proof.node q89 q50
                                                      have q146 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q52 q88) (@Cash.Proof.ajs ℝ q4 q50 q89) (@Cash.Proof.aj ℝ q4 q144 q145)
                                                      have q147 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q129 q142) (Cash.Proof.node q144 q145)
                                                      have q148 := Cash.Proof.mulL _ _ _ _ _ _ q132 q139 (Cash.Proof.both _ _ _ _ _ _ _ q143 q146 q147)
                                                      have q149 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q114) (@Eq.refl Bool true)
                                                      have q150 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q60) rfl
                                                      have q151 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q56) (@Eq.refl Bool true)
                                                      let q152 := Cash.Proof.leaf ⟨1, 0, 0⟩ q60
                                                      let q153 := Cash.Proof.node q152 q81
                                                      have q154 := @Cash.Proof.mulL ℝ _ q63 q57 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q152 q81 q153 q150 q151 (@Cash.Proof.aj ℝ q4 q152 q81)
                                                      let q155 := Cash.Proof.leaf ⟨1, 0, 0⟩ q114
                                                      have q156 := Cash.Proof.mulL _ _ _ _ _ _ q149 q154 (@Cash.Proof.aj ℝ q4 q155 q153)
                                                      have q157 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q126) (@Eq.refl Bool true)
                                                      have q158 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q65) rfl
                                                      let q159 := Cash.Proof.leaf ⟨0, 1, 0⟩ q126
                                                      let q160 := Cash.Proof.leaf ⟨0, 1, 0⟩ q65
                                                      have q161 := Cash.Proof.mulL _ _ _ _ _ _ q157 q158 (@Cash.Proof.aj ℝ q4 q159 q160)
                                                      let q162 := Cash.Proof.node q159 q160
                                                      have q163 := @Cash.Proof.aj ℝ q4 q162 (Cash.Proof.node q155 q153)
                                                      have q164 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q51) (@Eq.refl Bool true)
                                                      have q165 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q78) (@Eq.refl Bool true)
                                                      let q166 := Cash.Proof.leaf ⟨1, 0, 0⟩ q51
                                                      have q167 := Cash.Proof.mulL _ _ _ _ _ _ q164 q165 (@Cash.Proof.aj ℝ q4 q166 q79)
                                                      have q168 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q76) (@Eq.refl Bool true)
                                                      have q169 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre b 1 Cash.Proof.eps)
                                                      have q170 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q169 rfl
                                                      let q171 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)
                                                      let q172 := Cash.Proof.node q77 q171
                                                      have q173 := @Cash.Proof.mulL ℝ _ q89 q50 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q77 q171 q172 q168 q170 (@Cash.Proof.aj ℝ q4 q77 q171)
                                                      let q174 := Cash.Proof.node q166 q79
                                                      have q175 := Cash.Proof.mulL _ _ _ _ _ _ q167 q173 (@Cash.Proof.aj ℝ q4 q174 q172)
                                                      have q176 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q161 q156 q163) q175 (@Cash.Proof.aj ℝ _ _ _)
                                                      have q177 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q45 q148) q176
                                                      have q178 := @Cash.Proof.cLeaf ℝ q4 q114 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q179 := @Cash.Proof.aLeaf ℝ q4 q56 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      let q180 := Cash.Proof.leaf ⟨2, 0, 0⟩ q56
                                                      have q181 := Cash.Proof.right1 _ _ _ _ _ q179 (@Cash.Proof.aj ℝ q4 q152 q180)
                                                      let q182 := Cash.Proof.node q152 q180
                                                      have q183 := Cash.Proof.both _ _ _ _ _ _ _ q178 q181 (@Cash.Proof.azl ℝ q4 q182)
                                                      have q184 := Cash.Proof.right1 _ _ _ _ _ q183 (@Cash.Proof.aj ℝ q4 q162 q182)
                                                      have q185 := @Cash.Proof.aLeaf ℝ q4 q78 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                      let q186 := Cash.Proof.leaf ⟨0, 2, 0⟩ q78
                                                      have q187 := Cash.Proof.right1 _ _ _ _ _ q185 (@Cash.Proof.aj ℝ q4 q166 q186)
                                                      let q188 := Cash.Proof.node q166 q186
                                                      have q189 := Cash.Proof.right0 _ _ _ _ _ q187 (@Cash.Proof.aj ℝ q4 q188 q172)
                                                      have q190 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q162 q182) (Cash.Proof.node q188 q172)
                                                      have q191 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q118 q177 (Cash.Proof.both _ _ _ _ _ _ _ q184 q189 q190)
                                                      have q192 := @Cash.Proof.cLeaf ℝ q4 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q193 := @Cash.Proof.right1 ℝ _ q159 q160 q66 Cash.Proof.z q159 q192 (@Cash.Proof.azr ℝ q4 q159)
                                                      have q194 := @Cash.Proof.aLeaf ℝ q4 q56 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q195 := @Cash.Proof.right1 ℝ _ q152 q180 q57 q81 q153 q194 (@Cash.Proof.aj ℝ q4 q152 q81)
                                                      let q196 := Cash.Proof.node q159 q153
                                                      have q197 := @Cash.Proof.both ℝ _ q66 q57 q162 q182 q159 q153 q196 q193 q195 (@Cash.Proof.aj ℝ q4 q159 q153)
                                                      have q198 := @Cash.Proof.aLeaf ℝ q4 q78 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q199 := @Cash.Proof.right1 ℝ _ q166 q186 q88 q79 q174 q198 (@Cash.Proof.aj ℝ q4 q166 q79)
                                                      have q200 := @Cash.Proof.cLeaf ℝ q4 q76 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q201 := @Cash.Proof.right0 ℝ _ q77 q171 q89 Cash.Proof.z q171 q200 (@Cash.Proof.azl ℝ q4 q171)
                                                      let q202 := Cash.Proof.node q174 q171
                                                      have q203 := @Cash.Proof.both ℝ _ q88 q89 q188 q172 q174 q171 q202 q199 q201 (@Cash.Proof.aj ℝ q4 q174 q171)
                                                      have q204 := Cash.Proof.both _ _ _ _ _ _ _ q197 q203 (@Cash.Proof.aj ℝ q4 q196 q202)
                                                      have q206 := Cash.Proof.heqMul _ _ _ q45 (@Cash.Proof.mulL ℝ _ _ q27 q152 _ q79 _ (@Cash.Proof.mulL ℝ _ _ _ q152 q152 q159 _ (@Cash.Proof.mLeaf ℝ _ _ q60 q60 _ _ _
                                                        (@Cash.Proof.epsL ℝ q4 q60) (@Eq.refl Bool true)) (@Cash.Proof.mLeaf ℝ _ q21 q60 q126 _ _ _ q124 (@Eq.refl Bool true)) (@Cash.Proof.ajs ℝ _ q152 q159))
                                                        (@Cash.Proof.mLeaf ℝ _ q16 q60 q78 _ _ _ q135 (@Eq.refl Bool true)) (@Cash.Proof.aj ℝ _ _ q79))
                                                      have q207 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q78) rfl
                                                      have q208 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q126) rfl
                                                      have q209 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q60) rfl
                                                      let q210 := Cash.Proof.node q127 q63
                                                      have q211 := @Cash.Proof.mulL ℝ _ q159 q152 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q127 q63 q210 q208 q209 (@Cash.Proof.aj ℝ q4 q127 q63)
                                                      have q212 := Cash.Proof.mulL _ _ _ _ _ _ q211 q207 (@Cash.Proof.aj ℝ q4 q210 q88)
                                                      have q213 := @Cash.Proof.cLeaf ℝ q4 q126 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q214 := @Cash.Proof.left0 ℝ _ q152 q81 q63 Cash.Proof.z q81 q61 (@Cash.Proof.azl ℝ q4 q81)
                                                      have q215 := @Cash.Proof.both ℝ _ q159 q153 q127 q63 Cash.Proof.z q81 q81 q213 q214 (@Cash.Proof.azl ℝ q4 q81)
                                                      have q216 := @Cash.Proof.left1 ℝ _ q166 q79 q88 Cash.Proof.z q166 q86 (@Cash.Proof.azr ℝ q4 q166)
                                                      let q217 := Cash.Proof.node q166 q171
                                                      have q218 := @Cash.Proof.left0 ℝ _ q174 q171 q88 q166 q217 q216 (@Cash.Proof.aj ℝ q4 q166 q171)
                                                      have q219 := Cash.Proof.both _ _ _ _ _ _ _ q215 q218 (@Cash.Proof.aj ℝ q4 q81 q217)
                                                      have q222 := fun (q1 : ¬d < (b - a + d) / q2) => have q93 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q92 (@Cash.Proof.negLT ℝ _ d _ q1) :);
                                                        have q205 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q93 q191 q204 :); have q220 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q205 (Cash.Proof.heqMul _ _ _ q206 q212) q219 :);
                                                        have q221 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q59 q220 (@Cash.Proof.both ℝ _ q57 _ q81 q217 _ _ _ (@Cash.Proof.cLeaf ℝ _ q56 _ _ (@Eq.refl Bool true))
                                                        (@Cash.Proof.both ℝ _ q52 q50 q166 q171 _ _ _ (@Cash.Proof.cLeaf ℝ _ q51 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                                        (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q221 :)
                                                      exact Classical.byContradiction q222))
  exact (h ha ha0).mix (g hs hs0) hb' (by intro k hv hw; rw [m]; (set_option backward.isDefEq.respectTransparency false in
                                                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                  let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                  have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                  let q5 := Cash.Proof.pre t 1 Cash.Proof.eps
                                                                  let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                                                                  have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 t) q4 (@Cash.Proof.azr ℝ q3 q6)
                                                                  have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 ht
                                                                  let q9 := Cash.Proof.pre ⟪w, k⟫ 1 Cash.Proof.eps
                                                                  have q10 := @Cash.Proof.cLeaf ℝ q3 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (⟪w, k⟫)) q10
                                                                  let q12 := Cash.Proof.pre s 1 Cash.Proof.eps
                                                                  let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                                                  have q14 := @Cash.Proof.ajs ℝ q3 q13 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                                                                  have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 s) q11 q14
                                                                  have q16 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q15 hw
                                                                  have q17 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q12)
                                                                  have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
                                                                  have q19 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q9)
                                                                  have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q19 rfl
                                                                  have q21 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 q9)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 q12))
                                                                  have q22 := Cash.Proof.hmul _ _ _ _ _ q8 q16 (Cash.Proof.mulR _ _ _ _ _ _ q20 q18 q21)
                                                                  let q23 := Cash.Proof.pre b 1 Cash.Proof.eps
                                                                  have q24 := @Cash.Proof.cLeaf ℝ q3 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 b) q24
                                                                  have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                                                                  have q27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 t) (@Cash.Proof.normAtom ℝ q3 (⟪w, k⟫)) q26
                                                                  let q28 := Cash.Proof.pre ⟪v, k⟫ 1 Cash.Proof.eps
                                                                  let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
                                                                  let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 q9)
                                                                  have q31 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (⟪v, k⟫)) q27 (@Cash.Proof.aj ℝ q3 q29 q30)
                                                                  let q32 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
                                                                  have q33 := @Cash.Proof.aj ℝ q3 q29 (Cash.Proof.node q30 q32)
                                                                  have q34 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q30 q32) q33
                                                                  let q36 := t + 1
                                                                  let q37 := Cash.Proof.pre a 1 Cash.Proof.eps
                                                                  have q38 := @Cash.Proof.cLeaf ℝ q3 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 a) q38
                                                                  let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
                                                                  let q41 := Cash.Proof.leaf ⟨0, 1, 0⟩ q37
                                                                  have q42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 b) q39 (@Cash.Proof.ajs ℝ q3 q40 q41)
                                                                  let q43 := Cash.Proof.pre d 1 Cash.Proof.eps
                                                                  let q44 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
                                                                  have q45 := @Cash.Proof.aj ℝ q3 q41 (Cash.Proof.node q44 q40)
                                                                  have q46 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q40 q44) q45
                                                                  have q47 := Cash.Proof.normAdd _ _ _ _ _ q42 (@Cash.Proof.normAtom ℝ q3 d) q46
                                                                  let q48 := Cash.Proof.pre q36⁻¹ 1 Cash.Proof.eps
                                                                  have q49 := Cash.Proof.preL d _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q48)
                                                                  have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
                                                                  have q51 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q48)
                                                                  have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
                                                                  let q53 := Cash.Proof.pre d 1 q48
                                                                  let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ q53
                                                                  let q55 := Cash.Proof.pre b 1 q48
                                                                  let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
                                                                  have q57 := Cash.Proof.mulL _ _ _ _ _ _ q50 q52 (@Cash.Proof.aj ℝ q3 q54 q56)
                                                                  have q58 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q48)
                                                                  have q59 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q58 rfl
                                                                  let q60 := Cash.Proof.pre a 1 q48
                                                                  let q61 := Cash.Proof.leaf ⟨0, 1, 0⟩ q60
                                                                  let q62 := Cash.Proof.node q54 q56
                                                                  have q63 := Cash.Proof.mulL _ _ _ _ _ _ q59 q57 (@Cash.Proof.ajs ℝ q3 q61 q62)
                                                                  have q64 := Cash.Proof.normMul _ _ _ _ _ q47 (@Cash.Proof.normAtom ℝ q3 (q36⁻¹)) q63
                                                                  have q65 := Eq.trans (@Cash.Rules.div_rule ℝ q3 (b - a + d) q36) q64
                                                                  have q66 := @Cash.Proof.cLeaf ℝ q3 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q67 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 s) q66
                                                                  have q68 := Cash.Proof.normSub _ _ _ _ _ q65 q67 (@Cash.Proof.left1 ℝ _ q62 q61 _ _ _ (@Cash.Proof.ajs ℝ _ q61 _) (@Cash.Proof.aj ℝ _ q62 _))
                                                                  have q69 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q68 hs'
                                                                  have q71 := @Cash.Proof.cLeaf ℝ q3 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q72 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (⟪v, k⟫)) q71
                                                                  let q73 := Cash.Proof.leaf ⟨1, 0, 0⟩ q37
                                                                  have q74 := @Cash.Proof.aj ℝ q3 q73 (Cash.Proof.leaf ⟨0, 1, 0⟩ q28)
                                                                  have q75 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 a) q72 q74
                                                                  have q76 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q75 hv
                                                                  have q77 := Cash.Proof.right1 _ _ _ _ _ q71 (@Cash.Proof.azr ℝ q3 q73)
                                                                  have q78 := Cash.Proof.left1 _ _ _ _ _ q77 (@Cash.Proof.aj ℝ q3 q62 q73)
                                                                  let q79 := Cash.Proof.node q62 q73
                                                                  let q80 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q12) q61
                                                                  let q81 := Cash.Proof.node q30 (Cash.Proof.node q32 q80)
                                                                  have q82 := Cash.Proof.left0 _ _ _ _ _ q78 (@Cash.Proof.aj ℝ q3 q79 q81)
                                                                  have q85 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q86 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q87 := Cash.Proof.both _ _ _ _ _ _ _ q85 q86 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                  have q88 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ t _ q6 _ _ (@Cash.Proof.normAtom ℝ q3 t) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ q6 _)) q87
                                                                  let q89 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                                                  have q90 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q88 (@Cash.Proof.azl ℝ q3 q89)
                                                                  have q92 := fun (q84 : q36 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q90 q84
                                                                  have q94 := @Cash.Proof.ajs ℝ q3 q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                                  have q95 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 t) (@Cash.Proof.normOne ℝ q3) q94
                                                                  have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q48) rfl
                                                                  have q97 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q48)
                                                                  have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 rfl
                                                                  let q99 := Cash.Proof.leaf ⟨1, 0, 0⟩ q48
                                                                  let q100 := Cash.Proof.pre t 1 q48
                                                                  let q101 := Cash.Proof.leaf ⟨1, 0, 0⟩ q100
                                                                  have q102 := Cash.Proof.mulL _ _ _ _ _ _ q96 q98 (@Cash.Proof.ajs ℝ q3 q99 q101)
                                                                  have q103 := Cash.Proof.normMul _ _ _ _ _ q95 (@Cash.Proof.normAtom ℝ q3 (q36⁻¹)) q102
                                                                  have q104 := @Cash.Proof.cLeaf ℝ q3 q100 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q105 := @Cash.Proof.cLeaf ℝ q3 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  let q106 := Cash.Proof.leaf ⟨0, 1, 0⟩ q48
                                                                  have q107 := @Cash.Proof.both ℝ _ q101 q99 (Cash.Proof.leaf ⟨0, 1, 0⟩ q100) q106 Cash.Proof.z Cash.Proof.z Cash.Proof.z q104 q105 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                  have q108 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (Cash.Proof.normNeg _ _ _ q103 q107) (@Cash.Proof.aj ℝ _ _ _)
                                                                  have q110 := fun (q93 : q36 * q36⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q108 q93
                                                                  have q111 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 q36))
                                                                  have q113 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q114 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q115 := Cash.Proof.both _ _ _ _ _ _ _ q113 q114 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                  have q117 := fun (q112 : Cash.Proof.Holds Cash.Proof.Kind.eq q89) => have q116 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q112 (@Cash.Proof.hadd ℝ _ _ _ _ q6 _
                                                                    (@Cash.Proof.hpos ℝ _ _ rfl) q8 (@Cash.Proof.aj ℝ _ _ q6)) q115 :); (Cash.Proof.hfalse q116 :)
                                                                  have q118 := Or.resolve_left (Or.imp q92 q110 (And.right (And.right q111))) q117
                                                                  have q119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q37) rfl
                                                                  have q120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q3 q43) rfl
                                                                  have q121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q3 q23) rfl
                                                                  let q122 := Cash.Proof.leaf ⟨0, 1, 0⟩ q43
                                                                  have q123 := Cash.Proof.mulR _ _ _ _ _ _ q120 q121 (@Cash.Proof.aj ℝ q3 q122 q32)
                                                                  have q124 := @Cash.Proof.aj ℝ q3 q73 (Cash.Proof.node q122 q32)
                                                                  have q125 := Cash.Proof.preR a _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q48)
                                                                  have q126 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL t _ _ _ 1 q125) (@Eq.refl Bool true)
                                                                  have q127 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q125 rfl
                                                                  let q128 := Cash.Proof.pre t 1 q60
                                                                  let q129 := Cash.Proof.leaf ⟨0, 1, 0⟩ q128
                                                                  have q130 := Cash.Proof.mulL _ _ _ _ _ _ q126 q127 (@Cash.Proof.aj ℝ q3 q129 q61)
                                                                  have q131 := Cash.Proof.preR d _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q48)
                                                                  have q132 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 q131) rfl
                                                                  have q133 := @Cash.Proof.preR ℝ _ b q100 Cash.Proof.eps q100 1 (@Cash.Proof.epsR ℝ q3 q100)
                                                                  have q134 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q133 (@Eq.refl Bool true)
                                                                  let q135 := Cash.Proof.pre t 1 q53
                                                                  let q136 := Cash.Proof.leaf ⟨1, 0, 0⟩ q135
                                                                  let q137 := Cash.Proof.pre b 1 q100
                                                                  let q138 := Cash.Proof.leaf ⟨1, 0, 0⟩ q137
                                                                  have q139 := Cash.Proof.mulR _ _ _ _ _ _ q132 q134 (@Cash.Proof.ajs ℝ q3 q136 q138)
                                                                  have q140 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q131 rfl
                                                                  have q141 := Cash.Proof.preR b _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q48)
                                                                  have q142 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q141 rfl
                                                                  have q143 := @Cash.Proof.mulR ℝ _ q122 q32 q106 q54 q56 q62 q140 q142 (@Cash.Proof.aj ℝ q3 q54 q56)
                                                                  have q144 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q54 q138) (Cash.Proof.node q136 q56)
                                                                  have q145 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q138 q54) (@Cash.Proof.aj ℝ q3 q136 q56) q144
                                                                  have q146 := Cash.Proof.mulR _ _ _ _ _ _ q130 (Cash.Proof.mulL _ _ _ _ _ _ q139 q143 q145) (@Cash.Proof.ajs ℝ _ _ _)
                                                                  have q147 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q119 q123 q124) q146 (@Cash.Proof.both ℝ _ q73 _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ q73 _)
                                                                    (@Cash.Proof.both ℝ _ q122 q32 q129 q61 _ _ _ (@Cash.Proof.ajs ℝ _ q122 q129) (@Cash.Proof.aj ℝ _ q32 q61) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                  have q148 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q53) (@Eq.refl Bool true)
                                                                  have q149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q137) (@Eq.refl Bool true)
                                                                  let q150 := Cash.Proof.leaf ⟨0, 1, 0⟩ q53
                                                                  let q151 := Cash.Proof.leaf ⟨0, 1, 0⟩ q137
                                                                  have q152 := Cash.Proof.mulL _ _ _ _ _ _ q148 q149 (@Cash.Proof.aj ℝ q3 q150 q151)
                                                                  have q153 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q135) (@Eq.refl Bool true)
                                                                  have q154 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q55) (@Eq.refl Bool true)
                                                                  let q155 := Cash.Proof.leaf ⟨0, 1, 0⟩ q135
                                                                  let q156 := Cash.Proof.leaf ⟨0, 1, 0⟩ q55
                                                                  have q157 := Cash.Proof.mulL _ _ _ _ _ _ q153 q154 (@Cash.Proof.aj ℝ q3 q155 q156)
                                                                  let q158 := Cash.Proof.node q150 q151
                                                                  let q159 := Cash.Proof.node q155 q156
                                                                  have q160 := Cash.Proof.mulL _ _ _ _ _ _ q152 q157 (@Cash.Proof.aj ℝ q3 q158 q159)
                                                                  have q161 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q37) rfl
                                                                  have q162 := Cash.Proof.mulL _ _ _ _ _ _ q160 q161 (@Cash.Proof.aj ℝ _ _ q41)
                                                                  have q163 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q128) (@Eq.refl Bool true)
                                                                  have q164 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q43) rfl
                                                                  let q165 := Cash.Proof.leaf ⟨1, 0, 0⟩ q128
                                                                  have q166 := Cash.Proof.mulL _ _ _ _ _ _ q163 q164 (@Cash.Proof.aj ℝ q3 q165 q44)
                                                                  have q167 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q23) rfl
                                                                  have q168 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q60) (@Eq.refl Bool true)
                                                                  let q169 := Cash.Proof.leaf ⟨1, 0, 0⟩ q60
                                                                  have q170 := Cash.Proof.mulL _ _ _ _ _ _ q167 q168 (@Cash.Proof.aj ℝ q3 q40 q169)
                                                                  have q171 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q165 q44) (Cash.Proof.node q40 q169)
                                                                  have q172 := Cash.Proof.mulL _ _ _ _ _ _ q162 (Cash.Proof.mulL _ _ _ _ _ _ q166 q170 q171) (@Cash.Proof.aj ℝ _ _ _)
                                                                  have q173 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q118 q147) q172
                                                                  have q174 := @Cash.Proof.cLeaf ℝ q3 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q175 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 d) q174
                                                                  have q176 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 s) q175 (@Cash.Proof.ajs ℝ q3 q13 q122)
                                                                  have q177 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q176 hs
                                                                  have q178 := @Cash.Proof.left1 ℝ _ q165 q44 q122 Cash.Proof.z q165 q174 (@Cash.Proof.azr ℝ q3 q165)
                                                                  let q179 := Cash.Proof.node q13 q169
                                                                  have q180 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q169 q13) (@Cash.Proof.aj ℝ q3 q40 q179)
                                                                  let q181 := Cash.Proof.node q40 q179
                                                                  have q182 := Cash.Proof.both _ _ _ _ _ _ _ q178 q180 (@Cash.Proof.aj ℝ q3 q165 q181)
                                                                  have q183 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.node q158 q159) q41) (Cash.Proof.node q165 q181)
                                                                  have q184 := Cash.Proof.hadd _ _ _ _ _ q173 q177 (Cash.Proof.left1 _ _ _ _ _ q182 q183)
                                                                  have q185 := @Cash.Proof.preL ℝ _ t Cash.Proof.eps q53 q53 1 (@Cash.Proof.epsL ℝ q3 q53)
                                                                  have q186 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q185 (@Eq.refl Bool true)
                                                                  have q187 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR b _ _ _ 1 q97) rfl
                                                                  have q188 := @Cash.Proof.mulR ℝ _ q54 q56 q6 q136 q138 (Cash.Proof.node q138 q136) q186 q187 (@Cash.Proof.ajs ℝ q3 q136 q138)
                                                                  have q189 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q17 rfl
                                                                  have q190 := @Cash.Proof.preL ℝ _ t Cash.Proof.eps q60 q60 1 (@Cash.Proof.epsL ℝ q3 q60)
                                                                  have q191 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q190 (@Eq.refl Bool true)
                                                                  let q192 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 q12)
                                                                  have q193 := Cash.Proof.mulR _ _ _ _ _ _ q189 q191 (@Cash.Proof.aj ℝ q3 q192 q129)
                                                                  have q194 := Cash.Proof.mulR _ _ _ _ _ _ q188 q193 (@Cash.Proof.aj ℝ _ _ _)
                                                                  have q195 := @Cash.Proof.cLeaf ℝ q3 q137 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q196 := @Cash.Proof.left1 ℝ _ q150 q151 q138 Cash.Proof.z q150 q195 (@Cash.Proof.azr ℝ q3 q150)
                                                                  have q197 := @Cash.Proof.cLeaf ℝ q3 q135 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q198 := @Cash.Proof.left0 ℝ _ q155 q156 q136 Cash.Proof.z q156 q197 (@Cash.Proof.azl ℝ q3 q156)
                                                                  let q199 := Cash.Proof.node q150 q156
                                                                  have q200 := @Cash.Proof.both ℝ _ q158 q159 q138 q136 q150 q156 q199 q196 q198 (@Cash.Proof.aj ℝ q3 q150 q156)
                                                                  have q201 := Cash.Proof.left0 _ _ _ _ _ q200 (@Cash.Proof.aj ℝ q3 q199 q41)
                                                                  have q202 := @Cash.Proof.cLeaf ℝ q3 q128 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q203 := @Cash.Proof.right1 ℝ _ q192 q129 q165 Cash.Proof.z q192 q202 (@Cash.Proof.azr ℝ q3 q192)
                                                                  let q204 := Cash.Proof.node q192 q181
                                                                  have q205 := @Cash.Proof.left0 ℝ _ q165 q181 (Cash.Proof.node q192 q129) q192 q204 q203 (@Cash.Proof.aj ℝ q3 q192 q181)
                                                                  let q206 := Cash.Proof.node q199 q41
                                                                  have q207 := Cash.Proof.both _ _ _ _ _ _ _ q201 q205 (@Cash.Proof.aj ℝ q3 q206 q204)
                                                                  have q208 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q184 (Cash.Proof.hmul _ _ _ _ _ q8 q69 q194) q207
                                                                  have q209 := @Cash.Proof.cLeaf ℝ q3 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q210 := @Cash.Proof.cLeaf ℝ q3 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q211 := @Cash.Proof.both ℝ _ q54 q56 q150 q156 Cash.Proof.z Cash.Proof.z Cash.Proof.z q209 q210 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                  have q212 := @Cash.Proof.both ℝ _ q62 q73 q199 q41 Cash.Proof.z Cash.Proof.z Cash.Proof.z q211 q38 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                  have q213 := @Cash.Proof.cLeaf ℝ q3 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q214 := @Cash.Proof.cLeaf ℝ q3 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q215 := @Cash.Proof.cLeaf ℝ q3 q60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q216 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q12) q61 q13 q169 Cash.Proof.z Cash.Proof.z Cash.Proof.z q214 q215 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                  have q217 := @Cash.Proof.both ℝ _ q32 q80 q40 q179 Cash.Proof.z Cash.Proof.z Cash.Proof.z q213 q216 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                  let q218 := Cash.Proof.node q30 q192
                                                                  have q219 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q30 q192) q217 (@Cash.Proof.azr ℝ q3 q218)
                                                                  have q220 := @Cash.Proof.both ℝ _ q79 q81 q206 q204 Cash.Proof.z q218 q218 q212 q219 (@Cash.Proof.azl ℝ q3 q218)
                                                                  have q223 := fun (q1 : ¬⟪v, k⟫ + t * ⟪w, k⟫ < b) => have q35 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q31 q25 q34)
                                                                    (@Cash.Proof.negLT ℝ _ _ b q1) :); have q70 := (Cash.Proof.hadd _ _ _ _ _ q35 q69 (@Cash.Proof.both ℝ _ q29 _ q62 _ _ _ _ (@Cash.Proof.ajs ℝ _ q29 q62)
                                                                    (@Cash.Proof.left1 ℝ _ q30 q32 _ _ _ (@Cash.Proof.aj ℝ _ q32 _) (@Cash.Proof.aj ℝ _ q30 _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                                    have q83 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q70 q76 q82 :); have q221 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q83 q208 q220 :);
                                                                    have q222 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q22 q221 (@Cash.Proof.both ℝ _ _ _ q30 q192 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
                                                                    (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q222 :)
                                                                  exact Classical.byContradiction q223))

end Ceiling

/-- Positive horizontal normal (frame unimportant). -/
def hdir (S : Scene) : Normal S := .horiz Classical.ofNonempty

lemma hdir_same (F : Frame S) : (hdir S).Same (.horiz F) := Normal.horiz_same _ _


namespace Normal

lemma comm_cell (n : Normal S) (e : n.f = F) {U : Set F.M} (hu : IsCell U) (hc : c ≠ 0) :
    Function.Commute (n.cut p c) (p.e F U) := by
  subst F
  intro x
  unfold cut
  rw [p.inter _ (isCell_half _ hc) hu,p.inter _ hu (isCell_half _ hc),inter_comm]

lemma Same.refl (n : Normal S) : Same n n := ⟨rfl,rfl⟩

def Compatible (n m : Normal S) : Prop :=
  ∃ a b, n.Same a ∧ m.Same b ∧ a.f = b.f

lemma Compatible.comm (h : Compatible n m) (hc : c ≠ 0) (hd : d ≠ 0) :
    Function.Commute (n.cut p c) (m.cut p d) := by
  obtain ⟨a,b,e,g,eq⟩ := h
  rw [e.cut_eq _ hc,g.cut_eq _ hd]
  exact a.comm _ b eq hc hd

lemma Compatible.symm (h : Compatible n m) : Compatible m n := by
  obtain ⟨a,b,e,g,eq⟩ := h
  exact ⟨b,a,g,e,eq.symm⟩

def Horizontal (n : Normal S) := n = hdir S ∨ n = - hdir S

lemma Horizontal.same (h : Horizontal n) (F : Frame S) : ∃ a, n.Same a ∧ a.f = F := by
  rcases h with rfl|rfl
  · exact ⟨_,hdir_same F,rfl⟩
  · exact ⟨_,(hdir_same F).neg,rfl⟩

lemma Horizontal.compat (h : Horizontal n) (m : Normal S) : Compatible n m := by
  obtain ⟨a,e,eq⟩ := h.same m.f
  exact ⟨a,m,e,.refl m,eq⟩

lemma Horizontal.comm (h : Horizontal n) {U : Set F.M} (hu : IsCell U) (hc : c ≠ 0) :
    Function.Commute (n.cut p c) (p.e F U) := by
  obtain ⟨a,e,eq⟩ := h.same F
  rw [e.cut_eq _ hc]
  exact a.comm_cell eq hu hc

lemma horiz_pos : (hdir S).Horizontal := Or.inl rfl
lemma horiz_neg : (-hdir S).Horizontal := Or.inr rfl

end Normal

/-! ## Lines in tripod frames -/

/-- A line through two rays. -/
structure Line where
  axis : Axis
  fst : Fin 3
  snd : Fin 3
  ne : fst ≠ snd
deriving DecidableEq

namespace Line

instance : Finite Line :=
  Finite.of_injective (fun l => (l.axis,l.fst,l.snd))
    (by rintro ⟨i,r,s,h⟩ ⟨j,t,u,g⟩ e; cases e; rfl)

instance : InvolutiveNeg Line where
  neg l := ⟨l.axis,l.snd,l.fst,l.ne.symm⟩
  neg_neg _ := rfl

variable (l : Line)

@[simp] lemma neg_axis : (-l).axis = l.axis := rfl
@[simp] lemma neg_fst : (-l).fst = l.snd := rfl
@[simp] lemma neg_snd : (-l).snd = l.fst := rfl

def base (i : Axis) : Line := ⟨i,0,1,by decide⟩

@[simp] lemma axis_base (i : Axis) : (base i).axis = i := rfl

/-- Same first ray. -/
def Fork (l m : Line) := l.axis = m.axis ∧ l.fst = m.fst

def Compatible (l m : Line) := l = m ∨ l = -m ∨ l.axis ≠ m.axis


namespace Compatible

variable {l m : Line}

lemma symm (h : l.Compatible m) : m.Compatible l := by
  rcases h with rfl|rfl|h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (neg_neg _).symm)
  · exact Or.inr (Or.inr h.symm)

lemma neg (h : l.Compatible m) : (-l).Compatible m := by
  rcases h with rfl|rfl|h
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (neg_neg _)
  · exact Or.inr (Or.inr h)

lemma refl (l : Line) : l.Compatible l := Or.inl rfl

lemma diff (h : l.axis ≠ m.axis) : l.Compatible m := Or.inr (Or.inr h)

end Compatible

variable (T : Tripods S)

def apt := (T.line l.axis _ _ l.ne).choose
def frame := Frame.ofApt (l.apt T)

def wrap (F : Frame S) (x : F.E) (hx : x ≠ 0) (c : ℝ) : Normal S :=
  ⟨F, xy c x, fun e => hx (congrArg (·.snd) e)⟩

def tilt := wrap (l.frame T) (1 : ℝ) (show (1:ℝ) ≠ 0 from one_ne_zero)

lemma site_wrap (x : F.E) (hx : x ≠ 0) :
    (wrap F x hx c).site = (c, F.apt.y x) := rfl

lemma site_neg_wrap (x : F.E) (hx : x ≠ 0) :
    (-wrap F x hx c).site = (-c, F.apt.y (-x)) := rfl

lemma site : (l.tilt T c).site = (c, T.ray l.axis l.fst) :=
  Prod.ext rfl (T.line l.axis _ _ l.ne).choose_spec.1

lemma site_neg : (-(l.tilt T c)).site = (-c, T.ray l.axis l.snd) :=
  Prod.ext rfl (T.line l.axis _ _ l.ne).choose_spec.2

lemma tilt_flip (c : ℝ) : ((-l).tilt T c).Same (-l.tilt T (-c)) := by
  simp [Normal.Same,site_neg,site]

lemma flip (c : ℝ) : ((-l).tilt T (-c)).Same (-l.tilt T c) := by
  simpa using tilt_flip l T (-c)

variable {l r : Line}

lemma Fork.site (h : l.Fork r) (c : ℝ) : (l.tilt T c).site = (r.tilt T c).site := by
  rw [Line.site,Line.site,h.1,h.2]

lemma staffed (x : F.E) (hx : x ≠ 0) (h : F.apt.y x = T.ray l.axis l.fst)
    (g : F.apt.y (-x) = T.ray l.axis l.snd) (c : ℝ) :
    (l.tilt T c).Same (wrap F x hx c) := by
  simp [Normal.Same,site,site_neg,site_wrap,site_neg_wrap,h,g]

lemma Compatible.tilt (e : l.Compatible r) (c d : ℝ) :
    (l.tilt T c).Compatible (r.tilt T d) := by
  rcases e with rfl|rfl|h
  · exact ⟨_,_,.refl _,.refl _,rfl⟩
  · exact ⟨_,_,r.tilt_flip T c,.refl _,rfl⟩
  obtain ⟨F,x,y,hx,hy,x1,x2,y1,y2⟩ := T.pair _ _ h _ _ _ _ l.ne r.ne
  exact ⟨_,_,staffed T x hx x1 x2 _,staffed T y hy y1 y2 _,rfl⟩

end Line

/-- At horizontal rate t one can adjust the tilt. -/
lemma Ceiling.tilt {T : Tripods S} {l : Line} {b t : ℝ}
    (h : Ceiling (l.tilt T c) p b x)
    (up : Ceiling (hdir S) p t x) (lo : Ceiling (-hdir S) p (-t) x) (d : ℝ) :
    Ceiling (l.tilt T d) p (b + (d-c)*t) x := by
  let F := l.frame T
  let u : F.E := (1:ℝ)
  let w : ℝ → F.M := fun a => xy a u
  have ne (a : ℝ) : w a ≠ 0 := (l.tilt T a).ne
  have hh : Ceiling ⟨F,w c,ne c⟩ p b x := h
  rcases le_total c d with e|e
  · exact hh.mix (up.cross (hdir_same F).1) (sub_nonneg.mpr e) (by
      intro k
      change ⟪xy d u,k⟫ = ⟪xy c u,k⟫ + _ * ⟪F.H,k⟫
      rw [Normal.inner_xy,Normal.inner_xy,Normal.inner_horiz]
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := d * WithLp.fst k + ⟪u, WithLp.snd k⟫
       let q3 := c * WithLp.fst k + ⟪u, WithLp.snd k⟫ + (d - c) * WithLp.fst k
       let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       have q6 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre c 1 Cash.Proof.eps)
       have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (WithLp.fst k) _ _ _ 1 q6) rfl
       have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 c) (@Cash.Proof.normAtom ℝ q5 (WithLp.fst k)) q7
       have q9 := Cash.Proof.normAdd _ _ _ _ _ q8 (@Cash.Proof.normAtom ℝ q5 (⟪u, WithLp.snd k⟫)) (@Cash.Proof.ajs ℝ _ _ _)
       have q10 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (WithLp.fst k) 1 Cash.Proof.eps)
       have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d _ _ _ 1 q10) rfl
       have q12 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (WithLp.fst k) _ _ _ 1 q6) rfl
       have q13 := Cash.Proof.mulL _ _ _ _ _ _ q11 q12 (@Cash.Proof.ajs ℝ _ _ _)
       have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ d c _ _ _ (@Cash.Proof.normAtom ℝ _ d) (@Cash.Proof.normNeg ℝ _ c _ _ (@Cash.Proof.normAtom ℝ q5 c) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.aj ℝ _ _ _))
         (@Cash.Proof.normAtom ℝ q5 (WithLp.fst k)) q13
       have q15 := Cash.Proof.normAdd _ _ _ _ _ q9 q14 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
       have q16 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normMul ℝ _ d _ _ _ _ (@Cash.Proof.normAtom ℝ _ d) (@Cash.Proof.normAtom ℝ q5 (WithLp.fst k)) q11) (@Cash.Proof.normAtom ℝ q5 (⟪u, WithLp.snd k⟫)) (@Cash.Proof.ajs ℝ _ _ _)
       have q17 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre ⟪u, WithLp.snd k⟫ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q18 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre d 1 (Cash.Proof.pre (WithLp.fst k) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q19 := Cash.Proof.both _ _ _ _ _ _ _ q17 q18 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q20 := Cash.Proof.normSub _ _ _ _ _ q15 (Cash.Proof.normNeg _ _ _ q16 q19) q19
       have q21 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ q20 q4
       have q24 := fun (q22 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q2 q3 _ _ _ q16 (@Cash.Proof.normNeg ℝ _ q3 _ _ q15 q19) q19) q22
       have q26 := @Cash.Proof.mzl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
       have q27 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q5) q26
       have q29 := fun (q25 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q28 := (Cash.Proof.hadd _ _ _ _ _ q25 q27 (@Cash.Proof.azl ℝ q5 Cash.Proof.z) :); (Cash.Proof.hfalse q28 :)
       have q32 := fun (q1 : ¬q2 = q3) => have q30 := (Or.resolve_left (Or.imp q21 q24 (Cash.Proof.neCases _ _ _ q1)) q29 :); have q31 := (Cash.Proof.hadd _ _ _ _ _ q30 (@Cash.Proof.hz ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z) :);
         (Cash.Proof.hfalse q31 :)
       exact Classical.byContradiction q32))
  rw [show (d-c)*t=(c-d)*(-t) by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := (c - d) * -t
                                  let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                  have q5 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 t) q5
                                  have q7 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre t 1 Cash.Proof.eps)
                                  have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL c _ _ _ 1 q7) rfl
                                  have q9 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d _ _ _ 1 q7) rfl
                                  have q10 := Cash.Proof.mulL _ _ _ _ _ _ q8 q9 (@Cash.Proof.aj ℝ _ _ _)
                                  have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ c d _ _ _ (@Cash.Proof.normAtom ℝ _ c) (@Cash.Proof.normNeg ℝ _ d _ _ (@Cash.Proof.normAtom ℝ _ d) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
                                    (@Cash.Proof.aj ℝ _ _ _)) q6 q10
                                  have q12 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre c 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 c) q12
                                  have q14 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps))
                                  have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 d) q13 q14
                                  have q16 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL c _ _ _ 1 q7) rfl
                                  have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d _ _ _ 1 q7) rfl
                                  have q18 := Cash.Proof.mulL _ _ _ _ _ _ q16 q17 (@Cash.Proof.aj ℝ _ _ _)
                                  have q19 := Cash.Proof.normMul _ _ _ _ _ q15 (@Cash.Proof.normAtom ℝ q4 t) q18
                                  have q20 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre c 1 (Cash.Proof.pre t 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q21 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre d 1 (Cash.Proof.pre t 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q22 := Cash.Proof.both _ _ _ _ _ _ _ q20 q21 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                  have q23 := Cash.Proof.normSub _ _ _ _ _ q11 (Cash.Proof.normNeg _ _ _ q19 q22) q22
                                  have q24 := fun (q3 : Cash.Proof.cmp Cash.Proof.Kind.gt ((d - c) * t) q2) => Cash.Proof.certify _ _ _ _ q23 q3
                                  have q27 := fun (q25 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 ((d - c) * t)) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ _ q2 _ _ _ q19 (@Cash.Proof.normNeg ℝ _ q2 _ _ q11 q22) q22) q25
                                  have q29 := @Cash.Proof.mzl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                  have q30 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q4) q29
                                  have q32 := fun (q28 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q31 := (Cash.Proof.hadd _ _ _ _ _ q28 q30 (@Cash.Proof.azl ℝ q4 Cash.Proof.z) :); (Cash.Proof.hfalse q31 :)
                                  have q35 := fun (q1 : ¬(d - c) * t = q2) => have q33 := (Or.resolve_left (Or.imp q24 q27 (Cash.Proof.neCases _ _ _ q1)) q32 :); have q34 := (Cash.Proof.hadd _ _ _ _ _ q33 (@Cash.Proof.hz ℝ q4)
                                    (@Cash.Proof.azl ℝ q4 Cash.Proof.z) :); (Cash.Proof.hfalse q34 :)
                                  exact Classical.byContradiction q35)]
  exact hh.mix (lo.cross (hdir_same F).2) (sub_nonneg.mpr e) (by
    intro k
    change ⟪xy d u,k⟫ = ⟪xy c u,k⟫ + _ * ⟪-F.H,k⟫
    rw [Normal.inner_xy,Normal.inner_xy,inner_neg_left,Normal.inner_horiz]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := d * WithLp.fst k + ⟪u, WithLp.snd k⟫
     let q3 := c * WithLp.fst k + ⟪u, WithLp.snd k⟫ + (c - d) * -WithLp.fst k
     let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q6 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre c 1 Cash.Proof.eps)
     have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (WithLp.fst k) _ _ _ 1 q6) rfl
     have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 c) (@Cash.Proof.normAtom ℝ q5 (WithLp.fst k)) q7
     have q9 := Cash.Proof.normAdd _ _ _ _ _ q8 (@Cash.Proof.normAtom ℝ q5 (⟪u, WithLp.snd k⟫)) (@Cash.Proof.ajs ℝ _ _ _)
     have q10 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (WithLp.fst k) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (WithLp.fst k)) q10
     have q12 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (WithLp.fst k) 1 Cash.Proof.eps)
     have q13 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d _ _ _ 1 q12) rfl
     have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (WithLp.fst k) _ _ _ 1 q6) rfl
     have q15 := Cash.Proof.mulL _ _ _ _ _ _ q13 q14 (@Cash.Proof.ajs ℝ _ _ _)
     have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ c d _ _ _ (@Cash.Proof.normAtom ℝ q5 c) (@Cash.Proof.normNeg ℝ _ d _ _ (@Cash.Proof.normAtom ℝ _ d) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) q11 q15
     have q17 := Cash.Proof.normAdd _ _ _ _ _ q9 q16 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d _ _ _ 1 q12) rfl
     have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 d) (@Cash.Proof.normAtom ℝ q5 (WithLp.fst k)) q18
     have q20 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 (Cash.Proof.pre (WithLp.fst k) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ⟪u, WithLp.snd k⟫ 1 Cash.Proof.eps))
     have q21 := Cash.Proof.normAdd _ _ _ _ _ q19 (@Cash.Proof.normAtom ℝ q5 (⟪u, WithLp.snd k⟫)) q20
     have q22 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre ⟪u, WithLp.snd k⟫ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q23 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre d 1 (Cash.Proof.pre (WithLp.fst k) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q25 := Cash.Proof.normSub _ _ _ _ _ q17 (Cash.Proof.normNeg _ _ _ q21 q24) q24
     have q26 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ q25 q4
     have q29 := fun (q27 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q2 q3 _ _ _ q21 (@Cash.Proof.normNeg ℝ _ q3 _ _ q17 q24) q24) q27
     have q31 := @Cash.Proof.mzl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q32 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q5) q31
     have q34 := fun (q30 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q33 := (Cash.Proof.hadd _ _ _ _ _ q30 q32 (@Cash.Proof.azl ℝ q5 Cash.Proof.z) :); (Cash.Proof.hfalse q33 :)
     have q37 := fun (q1 : ¬q2 = q3) => have q35 := (Or.resolve_left (Or.imp q26 q29 (Cash.Proof.neCases _ _ _ q1)) q34 :); have q36 := (Cash.Proof.hadd _ _ _ _ _ q35 (@Cash.Proof.hz ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z) :);
       (Cash.Proof.hfalse q36 :)
     exact Classical.byContradiction q37))

end OAI.NumberTheory.RankCircuits.Sharp
