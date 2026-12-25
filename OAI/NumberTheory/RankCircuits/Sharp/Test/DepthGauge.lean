-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Test.Channel
public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Track

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Spectrum NumberField

namespace Radio

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {S : Scene} {p : Nat.Primes} {α : Type} [Finite α]
  (u : Radio K S p α)

/-- Witt depth measured through all digits. -/
def gauge (d : ℝ) : Ideal u.A where
  carrier := {x | ∀ k, W.Deep k d x}
  zero_mem' := fun _ => W.deep_zero
  add_mem' hx hy k := (hx k).add (hy k)
  smul_mem' _ _ hx k := (hx k).mul_left _

lemma mem_gauge (d : ℝ) (x : u.A) : x ∈ u.gauge d ↔ ∀ k, W.Deep k d x := Iff.rfl

lemma gauge_mul (a b : ℝ) :
    u.gauge a * u.gauge b ≤ u.gauge (a+b) :=
  Ideal.mul_le.mpr (fun _ hx _ hy k => (hx k).mul (hy k))

lemma gauge_sat (d : ℝ) (x : u.A) (n : ℕ) (hn : 0 < n)
    (h : (n : u.A)*x ∈ u.gauge d) : x ∈ u.gauge d := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hd : p.val ∣ n
    · obtain ⟨m,rfl⟩ := hd
      rw [Nat.cast_mul,mul_assoc] at h
      have hm := Nat.pos_of_mul_pos_left hn
      exact ih m (by (set_option backward.isDefEq.respectTransparency false in
                      let q2 : (Cash.Proof.Setup ℚ) := { f := Rat.instField, o := Rat.linearOrder, h := Rat.instIsStrictOrderedRing }
                      have q3 := @Cash.Proof.aLeaf ℚ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q4 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNat ℚ q2 1) (@Cash.Proof.normOne ℚ q2) q3
                      have q5 := @Cash.Proof.cLeaf ℚ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                      have q6 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 1) Cash.Proof.eps) _ _ q4 q5
                      have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℚ q2 (Nat.cast p.val)) q6 (@Cash.Proof.ajs ℚ _ _ _)
                      have q8 := Nat.Prime.one_lt (@Subtype.property ℕ (fun p => Nat.Prime p) p)
                      have q9 := @Cash.Proof.sendGap ℚ q2 ℕ (Cash.embeddingNat ℚ) 1 p.val rfl q8
                      have q10 := @Cash.Proof.aLeaf ℚ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q11 := @Cash.Proof.aj ℚ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.val) 1 Cash.Proof.eps))
                      have q12 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℚ q2 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q7 q9) (Cash.Proof.right0 _ _ _ _ _ q10 q11)
                      have q13 := @Cash.Proof.azl ℚ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                      have q14 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℚ q2) (@Cash.Proof.normOne ℚ q2) q13
                      have q15 := @Cash.Proof.cLeaf ℚ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q16 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q14 q15
                      have q17 := @Cash.Proof.ajs ℚ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                      have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℚ q2 (Nat.cast m)) q16 q17
                      have q19 := @Cash.Proof.sendGap ℚ q2 ℕ (Cash.embeddingNat ℚ) 0 m rfl hm
                      have q20 := @Cash.Proof.azl ℚ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps))
                      have q21 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℚ q2 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q18 q19) (Cash.Proof.right0 _ _ _ _ _ q15 q20)
                      have q22 := @Cash.Proof.epsL ℚ q2 (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps)
                      have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q22 rfl
                      have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast p.val) _ _ _ 1 q22) rfl
                      have q25 := @Cash.Proof.aj ℚ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.val) 1 (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps)))
                      have q26 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q12 q21 (Cash.Proof.mulL _ _ _ _ _ _ q23 q24 q25)
                      have q27 := Eq.trans (@Cash.Rules.castNatMul ℚ q2 p.val m) (@Cash.Proof.normMul ℚ _ _ _ _ _ _ (@Cash.Proof.normAtom ℚ q2 (Nat.cast p.val)) (@Cash.Proof.normAtom ℚ q2 (Nat.cast m)) q24)
                      have q28 := @Cash.Proof.cLeaf ℚ q2 (Cash.Proof.pre (Nat.cast p.val) 1 (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q29 := @Cash.Proof.aj ℚ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast p.val) 1 (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps)))
                      have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℚ q2 (Nat.cast m)) (Cash.Proof.normNeg _ _ _ q27 q28) q29
                      have q33 := fun (q1 : ¬m < p.val * m) => have q31 := (@Cash.Proof.sendCmp ℚ q2 ℕ (Cash.embeddingNat ℚ) Cash.Proof.Kind.ge (p.val * m) m (Cash.Proof.negLT _ _ _ q1) :);
                        have q32 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q26 (Cash.Proof.certify _ _ _ _ q30 q31) (@Cash.Proof.both ℚ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℚ _ _ _ _ rfl) q28 (@Cash.Proof.azl ℚ _ _)) :);
                        (Cash.Proof.hfalse q32 :)
                      exact Classical.byContradiction q33)) hm
        (fun k => W.deep_p_mul.mp (h (k+1)))
    intro k
    have hp : IsCoprime (p.val : u.A) (n : u.A) := by
      simpa using ((p.property.coprime_iff_not_dvd.mpr hd).isCoprime.map
        (Int.castRingHom u.A))
    obtain ⟨a,b,e⟩ := hp.pow_left (m := k)
    rw [← one_mul x, ← e,add_mul,mul_assoc,mul_assoc]
    exact ((W.deep_of_p_pow_dvd (dvd_mul_right _ x)).mul_left a).add ((h k).mul_left b)

lemma mem_map_iff (I : Ideal u.A) (x : u.B) :
    x ∈ Ideal.map (Over.ofL K) I ↔ ∀ i, u.coord i x ∈ I := by
  constructor
  · intro hx i
    suffices ∀ y, u.coord i (x*y) ∈ I by simpa using this 1
    change x ∈ Submodule.span u.B (Over.ofL K '' (I : Set u.A)) at hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨a,ha,rfl⟩ := h
      intro y
      rw [coord,Over.coord_ofL_mul]
      exact Ideal.mul_mem_right _ _ ha
    | zero => simp
    | add a b _ _ ha hb =>
      intro y; rw [add_mul,map_add]; exact add_mem (ha y) (hb y)
    | smul a x _ h =>
      intro y; rw [smul_eq_mul,mul_comm a,mul_assoc]; exact h _
  · intro h
    rw [← Over.expand (RingOfIntegers.basis K) x]
    exact sum_mem fun i _ =>
      Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (h i))

def digit (d : ℝ) : u.Channel where
  I := Ideal.map (Over.ofL K) (u.gauge d)
  stable F U _ x hx := by
    rw [u.mem_map_iff] at hx ⊢
    intro i
    rw [coord_oe]
    let f := u.w.M.wact.e F U
    exact fun k => (hx i k).apply f.toAddMonoidHom (fun t z => f.map_smul t z)
  sat n hn x hx := by
    rw [u.mem_map_iff] at hx ⊢
    exact fun i => u.gauge_sat d _ n hn (by rw [← nsmul_eq_mul, ← map_nsmul]; exact hx i)

lemma digit_mem (d : ℝ) (x : u.B) :
    x ∈ (u.digit d).I ↔ ∀ i k, W.Deep k d (u.coord i x) :=
  u.mem_map_iff _ _

lemma digit_product (a b : ℝ) :
    (u.digit a).port.Product (u.digit b).port (u.digit (a+b)).port := by
  apply Channel.product
  change Ideal.map _ _ * Ideal.map _ _ ≤ _
  rw [← Ideal.map_mul]
  exact Ideal.map_mono (u.gauge_mul ..)

lemma digit_nonpos {a : ℝ} (ha : a ≤ 0) (x) : (u.digit a).port x := by
  refine Channel.full _ (top_unique ?_) x
  intro y _
  exact (u.digit_mem ..).mpr (fun _ _ => W.deep_nonpos ha)

/-- Left-continuous envelope (on ultrapower, a digit-depth gauge may
lose infinitesimal depth). -/
def depth (a : ℝ) :=
  Stage.Port.meet (fun b : Set.Iio a => (u.digit b).port)

lemma depth_all (a) : (u.depth a).All :=
  fun l _ hx t b => (u.digit b).all l (hx b) t

lemma depth_ideal (a) : (u.depth a).Ideal :=
  fun _ hx y b => (u.digit b).ideal (hx b) y

lemma depth_stable (a) : (u.depth a).Stable :=
  fun F U hu x hx b => (u.digit b).port_stable F U hu x (hx b)

lemma depth_mono {a b} (h : a ≤ b) : u.depth b ≤ u.depth a :=
  fun _ hx c => hx ⟨c, lt_of_lt_of_le c.property h⟩

lemma depth_product (a b) :
    (u.depth a).Product (u.depth b) (u.depth (a+b)) := by
  rintro x y hx hy ⟨c,hc : c < a+b⟩
  obtain ⟨d,hd,hd'⟩ := exists_between (show c-b < a by (set_option backward.isDefEq.respectTransparency false in
                                                        let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                        have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 a) q3
                                                        have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q5
                                                        have q7 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
                                                        have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 c) q6 q7
                                                        have q9 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps)))
                                                          (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                                        have q11 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre c 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 c) q11
                                                        have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ a b _ _ _ (@Cash.Proof.normAtom ℝ q2 a) (@Cash.Proof.normAtom ℝ q2 b) (@Cash.Proof.ajs ℝ _ _ _)) q12
                                                          (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                        have q14 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 hc
                                                        have q16 := fun (q1 : ¬c - b < a) => have q10 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q8 q4 q9) (Cash.Proof.negLT _ _ _ q1) :);
                                                          have q15 := (Cash.Proof.hadd _ _ _ _ _ q10 q14 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q11 (@Cash.Proof.azl ℝ _ _))
                                                          (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q15 :)
                                                        exact Classical.byContradiction q16))
  simpa using u.digit_product d (c-d) (hx ⟨_,hd'⟩) (hy ⟨_,show c-d < b by (set_option backward.isDefEq.respectTransparency false in
                                                                           let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                           have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                           have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q3
                                                                           have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre d 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                           have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 d) q5
                                                                           have q7 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps))
                                                                           have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 c) q6 q7
                                                                           have q9 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                             (Cash.Proof.pre c 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
                                                                           have q11 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre c 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                           have q12 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                           have q13 := Cash.Proof.both _ _ _ _ _ _ _ q11 q12 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                           have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ c b _ _ _ (@Cash.Proof.normAtom ℝ q2 c) q4 (@Cash.Proof.aj ℝ _ _ _)) q13
                                                                           have q15 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps))
                                                                           have q16 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                             (Cash.Proof.pre c 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
                                                                           have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 d) q14 (Cash.Proof.right0 _ _ _ _ _ q15 q16)
                                                                           have q18 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q17 hd
                                                                           have q20 := fun (q1 : ¬c - d < b) => have q10 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q8 q4 q9) (Cash.Proof.negLT _ _ _ q1) :);
                                                                             have q19 := (Cash.Proof.hadd _ _ _ _ _ q10 q18 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q11
                                                                             (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) q12 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q19 :)
                                                                           exact Classical.byContradiction q20)⟩)

lemma depth_zero (x) : u.depth 0 x :=
  fun b => u.digit_nonpos (show b.val < 0 from b.property).le x

def depthTrack (d fee : ℝ) : u.R.Track where
  port k r := u.depth (r*d - k * fee)
  free := by simpa using u.depth_zero
  all _ _ := u.depth_all _
  scalar _ _ := (u.depth_ideal _).scalar
  prod _ _ _ _ := by
    rw [Nat.cast_add,add_mul,add_mul,add_sub_add_comm]
    exact u.depth_product ..

/-- Paid to depth d. -/
def Paid (d : ℝ) (x : α → 𝓞 K) :=
  ∀ o : u.R.Point, u.depth (o.r * d) (o.e (u.hear x))

lemma paid_hit (d : ℝ) (x : α → 𝓞 K) :
    u.Paid d x ↔
      ∀ i l, u.w.Hit l 0 d (fun a => coeff i (x a)) := by
  constructor
  · intro hp i l V hV s a ha
    have pos : PosBand V := by
      obtain ⟨_,_,h,t⟩ := l.pos
      exact ⟨_,_,h,s.trans t⟩
    have e : u.depth a (u.R.p.e l.F V (u.hear x)) :=
      (u.depth_stable a).cell hV pos
        (isClosed_le (continuous_const (y := a)) (continuous_id'.mul continuous_const))
        (fun q hq => by simpa using ha q hq)
        (fun o ho => u.depth_mono ho (hp o))

    apply W.deep_of_lt
    intro b hb
    have h := ((u.digit b).at_hear l.F V x).mp (e ⟨b,hb⟩)
    have g := (u.digit_mem _ _).mp h i l.k
    rw [coord_recd] at g
    exact g
  · rintro h o ⟨a,ha⟩
    have op : IsOpen {r | a < r*d} :=
      isOpen_lt continuous_const (continuous_id'.mul continuous_const)
    obtain ⟨b,lo,hi,hb⟩ := reserve_band o.pos op ha
    let F : Frame S := Classical.ofNonempty
    have e : (u.digit a).port (u.R.p.e F (F.slab b) (u.hear x)) := by
      rw [Channel.at_hear,digit_mem]
      intro i k
      rw [coord_recd]
      exact h i ⟨F, _, F.slab_cell b, Stage.slab_pos .., k⟩
        _ (F.slab_cell b) Set.Subset.rfl a
        (fun q hq => by rw [zero_add]; exact (show a < q.fst*d from hb hq).le)
    exact e.of_band o lo hi

end Radio

end OAI.NumberTheory.RankCircuits.Sharp
