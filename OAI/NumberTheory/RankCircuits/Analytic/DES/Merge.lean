-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Analytic.DES.Cuts
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Batches
public import OAI.NumberTheory.RankCircuits.Place.Inertia

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Tally
open scoped BigOperators

/-- Test rectangle of primes and powers for an incoming band. -/
structure Cut where
  ps : Finset Nat.Primes
  js : Finset ℕ+

def Cut.unram (c : Cut) (K : Type) [Field K] [NumberField K] : Finset Nat.Primes :=
  c.ps.filter fun p => ¬ (p.val : ℤ) ∣ discr K

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  {S : Scene} {P : Setup F S}
  (ι : K →+* F)
  {α I : Type}

def paint (σ : Gal(K/ℚ)) : K →+* F := ι.comp σ.toAlgHom.toRingHom

/-- Frobenius shift. -/
def step [IsGalois ℚ K] {p : Nat.Primes} (v : FinEmb F p) (j : ℕ+) :=
  frobeniusAt (v.comp ι)^j.val

variable [IsGalois ℚ K]

/- Indicator of a color match. -/
open scoped Classical in
def matchFee (g σ τ : Gal(K/ℚ)) : ℝ :=
  if g * σ = τ then 1 else 0

def slice (c : Cut) (A B : Band) {p : Nat.Primes} (v : FinEmb F p) (σ τ : Gal(K/ℚ)) :=
  log p.val * ∑ j ∈ c.js, matchFee (step ι v j) σ τ * A.overlapMu B ((p.val : ℝ)^j.val)

def saving (c : Cut) (A B : Band) (σ τ : Gal(K/ℚ)) :=
  ∑ p ∈ c.unram K, 𝔼 v : FinEmb F p, slice ι c A B v σ τ

omit [NumberField F] in
lemma hit {p : Nat.Primes} (v : FinEmb F p) (j : ℕ+) (σ τ : Gal(K/ℚ))
    (h : step ι v j * σ = τ) (a : 𝓞 K) :
    ‖v (paint ι τ a) - v (paint ι σ a) ^ (p.val ^ j.val)‖ < 1 := by
  subst τ
  have e := pad_frob_iter (v.comp ι) j.val (σ • a)
  rw [← map_pow] at e
  have := (mem_padCenter _ _).mp (Ideal.Quotient.eq.mp e)
  change ‖(v.comp ι) ((step ι v j * σ) a - σ a ^ (p.val ^ j.val))‖ < 1 at this
  rw [map_sub, map_pow] at this
  exact this

omit [NumberField F] in
lemma collect (c : Cut) (A B : Band) {p : Nat.Primes} (v : FinEmb F p) (σ τ : Gal(K/ℚ)) :
    ∃ J : Finset ℕ,
      (∀ j ∈ J, 0 < j) ∧
      (∀ j ∈ J, ∀ a : 𝓞 K, ‖v (paint ι τ a) - v (paint ι σ a) ^ (p.val ^ j)‖ < 1) ∧
      slice ι c A B v σ τ = log p.val *
        ∑ j ∈ J, A.overlapMu B ((p.val : ℝ)^j) := by
  classical
  refine ⟨(c.js.filter (fun j => step ι v j * σ = τ)).map
    ⟨fun j : ℕ+ => j.val,Subtype.val_injective⟩, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hj
    exact k.pos
  · intro j hj
    obtain ⟨k,h,rfl⟩ := Finset.mem_map.mp hj
    exact hit ι v k σ τ (Finset.mem_filter.mp h).2
  · simp [Finset.sum_filter, slice, matchFee, ite_mul]
    left
    exact Finset.sum_congr rfl fun _ _ => rfl

structure Ordered (b : ℝ → Band) (t : Finset ℝ) : Prop where
  ratio : ∀ i ∈ t, (b i).b ≤ 2*(b i).a
  sep : ∀ i ∈ t, ∀ j ∈ t, i < j → (b i).b < (b j).a

lemma Ordered.subset {b : ℝ → Band} {t u : Finset ℝ}
    (h : Ordered b t) (g : u ⊆ t) : Ordered b u :=
  ⟨fun _ i => h.ratio _ (g i), fun _ i _ j => h.sep _ (g i) _ (g j)⟩

def orderTotal (m : ℝ → ℕ) (t : Finset ℝ) (j : ℝ) := m j + ∑ i ∈ t, m i

/-- Sufficient conditions at one merge. -/
structure Ready (K : Type) [Field K] [NumberField K] (b : ℝ → Band) (m : ℝ → ℕ)
    (t : Finset ℝ) (j : ℝ) (c : Cut) (s w : ℝ) : Prop where
  sorted : Ordered b (insert j t)
  above : ∀ i ∈ t, i < j
  pos : 0 < s
  depth : ∀ p ∈ c.unram K, orderTotal m t j * log p.val < s * (b j).a
  wide : ∃ T ≤ exp w, Safe K (radix (c.unram K) (orderTotal m t j)) T

def paid (K : Type) [Field K] [NumberField K] (w j : ℝ) : ℝ :=
  finrank ℚ K * (w + j + 2*exp (-j) - rdLog K / 2)

def point (s : ℝ) (x : Batch P K) := x.h - s * x.e

variable [Laws P] [Spectrum.WAPI] [Rebates P]
variable {b : ℝ → Band} {m : ℝ → ℕ} {t : Finset ℝ} {j : ℝ} {c : Cut} {s w : ℝ}
  (σ : ℝ → Gal(K/ℚ))

omit [Laws P] in
lemma sale_ready (r : Ready K b m t j c s w)
    (x : Desk P α) (f g : α → I → 𝓞 K)
    (hf : ∀ i ∈ t, ∀ l, PowerTag (paint ι (σ i)) (b i) (m i) x (fun a => f a l))
    (hg : ∀ l, PowerTag (paint ι (σ j)) (b j) (m j) x (fun a => g a l))
    (p : Nat.Primes) (hp : p ∈ c.unram K) :
    Sale x (f-g) s (orderTotal m t j) p (fun v =>
      ∑ i ∈ t, m i * (m j : ℝ) * slice ι c (b i) (b j) v (σ i) (σ j)) := by
  intro y carry v l
  have hj := Finset.mem_insert_self j t
  have hi (i : t) : i.val ∈ insert j t := Finset.mem_insert_of_mem i.property
  choose J pos hit price using fun i => collect ι c (b i) (b j) v (σ i) (σ j)
  beta_reduce
  rw [← Finset.sum_attach]
  simp_rw [price]
  have rebate := Rebates.rebate (P := P) K p (Finset.mem_filter.mp hp).2 v
  convert! rebate.multi y (fun i : t => b i) (b j)
    (fun i => r.sorted.ratio _ (hi i)) (r.sorted.ratio _ hj)
    (fun i k ne => (lt_or_gt_of_ne (fun e => ne (Subtype.ext e))).imp
      (r.sorted.sep _ (hi i) _ (hi k))
      (r.sorted.sep _ (hi k) _ (hi i)))
    (fun i => r.sorted.sep _ (hi i) _ hj (r.above _ i.property))
    (fun i => m i) (m j) (fun i => paint ι (σ i)) (paint ι (σ j))
    (fun a => f a l) (fun a => g a l)
    (fun i => (hf i i.property l).carry (carry.comp (fun a => f a l)))
    ((hg l).carry (carry.comp (fun a => g a l)))
    (orderTotal m t j) (by simp [orderTotal, Finset.sum_attach])
    s r.pos (r.depth p hp)
    (fun i => J i) (fun i => pos _) (fun i => hit _) using 1
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by (set_option backward.isDefEq.respectTransparency false in
                                            rename_i qi1 _
                                            let q2 : ℝ := Nat.cast (m qi1.val)
                                            let q3 := ∑ j_1 ∈ J qi1.val, Band.overlapMu (b qi1.val) (b j) (Nat.cast p.val ^ j_1)
                                            let q4 := q2 * Nat.cast (m j) * (log (Nat.cast p.val) * q3)
                                            let q5 := Nat.cast (m j) * log (Nat.cast p.val) * (q2 * q3)
                                            let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                            have q8 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (log (Nat.cast p.val)) 1 Cash.Proof.eps)
                                            have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast (m j)) _ _ _ 1 q8) rfl
                                            have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Nat.cast (m j))) (@Cash.Proof.normAtom ℝ q7 (log (Nat.cast p.val))) q9
                                            have q11 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre q3 1 Cash.Proof.eps)
                                            have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q11) (@Eq.refl Bool true)
                                            have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) (@Cash.Proof.normAtom ℝ q7 q3) q12
                                            have q14 := Cash.Proof.preL (log (Nat.cast p.val)) _ _ _ 1 q11
                                            have q15 := Cash.Proof.preR q2 _ _ _ 1 (Cash.Proof.preL (Nat.cast (m j)) _ _ _ 1 q14)
                                            have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 (@Eq.refl Bool true)
                                            have q17 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (Nat.cast (m j)) 1 Cash.Proof.eps)
                                            have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q17) rfl
                                            have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) (@Cash.Proof.normAtom ℝ q7 (Nat.cast (m j))) q18
                                            have q20 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (log (Nat.cast p.val)) 1 (Cash.Proof.pre q3 1 Cash.Proof.eps))
                                            have q21 := Cash.Proof.preL q2 _ _ _ 1 (Cash.Proof.preL (Nat.cast (m j)) _ _ _ 1 q20)
                                            have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 (@Eq.refl Bool true)
                                            have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                                            have q24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (log (Nat.cast p.val))) (@Cash.Proof.normAtom ℝ q7 q3) q23
                                            have q25 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre q2 1 (Cash.Proof.pre (Nat.cast (m j)) 1 (Cash.Proof.pre (log (Nat.cast p.val)) 1 (Cash.Proof.pre q3 1 Cash.Proof.eps)))) (⟨1, 0, 0⟩)
                                              (⟨0, 1, 0⟩) rfl
                                            have q26 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normMul _ _ _ _ _ q19 q24 q22) q25
                                            have q27 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q10 q13 q16) q26 q25
                                            have q28 := fun (q6 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q5) => Cash.Proof.certify _ _ _ _ q27 q6
                                            have q31 := fun (q29 : Cash.Proof.cmp Cash.Proof.Kind.gt q5 q4) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q4 q5 _ _ _ (Cash.Proof.normMul _ _ _ _ _ q19 q24 q22)
                                              (@Cash.Proof.normNeg ℝ _ q5 _ _ (Cash.Proof.normMul _ _ _ _ _ q10 q13 q16) q25) q25) q29
                                            have q33 := @Cash.Proof.mzl ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                            have q34 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q7) q33
                                            have q36 := fun (q32 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q35 := (Cash.Proof.hadd _ _ _ _ _ q32 q34 (@Cash.Proof.azl ℝ q7 Cash.Proof.z) :);
                                              (Cash.Proof.hfalse q35 :)
                                            have q39 := fun (q1 : ¬q4 = q5) => have q37 := (Or.resolve_left (Or.imp q28 q31 (Cash.Proof.neCases _ _ _ q1)) q36 :); have q38 := (Cash.Proof.hadd _ _ _ _ _ q37 (@Cash.Proof.hz ℝ q7)
                                              (@Cash.Proof.azl ℝ q7 Cash.Proof.z) :); (Cash.Proof.hfalse q38 :)
                                            exact Classical.byContradiction q39)

set_option maxHeartbeats 4000000 in
lemma merge_common [Fintype I] [Nonempty I] (r : Ready K b m t j c s w)
    (x y : Batch.On P K I) (cx : x.batch.Cube w) (cy : y.batch.Cube (w+j))
    (tx : ∀ i ∈ t, x.batch.Tagged (paint ι (σ i)) (b i) (m i))
    (ty : y.batch.Tagged (paint ι (σ j)) (b j) (m j)) :
    ∃ z : Batch P K,
      z.Cube w ∧
      (∀ i ∈ insert j t, z.Tagged (paint ι (σ i)) (b i) (m i)) ∧
      point s z ≤ point s x.batch + point s y.batch + s * paid K w j -
        ∑ i ∈ t, m i * (m j : ℝ) * saving ι c (b i) (b j) (σ i) (σ j) := by
  let d := x.desk.pair y.desk
  let f (a : x.α × y.α) := x.signal a.1
  let g (a : x.α × y.α) := y.signal a.2
  have tf (i) (hi : i ∈ t) (l) :
      PowerTag (paint ι (σ i)) (b i) (m i) d (fun a => f a l) :=
    (tx i hi l).carry ((x.desk.carry_fst y.desk).comp fun a => x.signal a l)
  have tg (l) : PowerTag (paint ι (σ j)) (b j) (m j) d (fun a => g a l) :=
    (ty l).carry ((x.desk.carry_snd y.desk).comp fun a => y.signal a l)
  obtain ⟨T,ht,safe⟩ := r.wide
  have bd : ∀ a l σ, |har σ ((f-g) a l)| ≤ (exp w + exp (w+j)) / 2 := by
    intro a l σ
    change |har σ (x.batch.signal a.1 l - y.batch.signal a.2 l)| ≤ _
    rw [map_sub]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 _ _ _ _ _ _ qi4 qi5
     let q2 := DFunLike.coe (har σ) ((Batch.On.batch x).signal a.1 l)
     let q3 := DFunLike.coe (har σ) ((Batch.On.batch y).signal a.2 l)
     let q4 := q2 - q3
     let q5 := |q4|
     let q6 := rexp (w + j)
     have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q9 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q10 := |q4|
     let q11 := Cash.Proof.pre q3 1 Cash.Proof.eps
     have q12 := @Cash.Proof.cLeaf ℝ q9 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q3) q12
     let q14 := Cash.Proof.pre q2 1 Cash.Proof.eps
     let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
     let q16 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
     have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q2) q13 (@Cash.Proof.ajs ℝ q9 q15 q16)
     let q18 := Cash.Proof.pre q5 1 Cash.Proof.eps
     have q19 := @Cash.Proof.cLeaf ℝ q9 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q5) q19
     let q21 := Cash.Proof.node q16 q15
     let q22 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
     have q23 := Cash.Proof.normSub _ _ _ _ _ q17 q20 (@Cash.Proof.ajs ℝ q9 q21 q22)
     have q25 := fun (q8 : q10 = q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q23 q8
     have q27 := @Cash.Proof.cLeaf ℝ q9 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q28 := @Cash.Proof.cLeaf ℝ q9 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q29 := Cash.Proof.both _ _ _ _ _ _ _ q27 q28 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
     let q31 := Cash.Proof.node q30 (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
     have q32 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q17 q29) q20 (@Cash.Proof.ajs ℝ q9 q31 q22)
     have q34 := fun (q26 : q10 = -q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q32 q26
     have q35 := And.right (And.right (@Cash.Rules.abs_rule ℝ q9 q4))
     have q37 := And.left (And.right (@Cash.Rules.abs_rule ℝ q9 q2))
     have q38 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q2 _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ q2 q15 _ (@Cash.Proof.normAtom ℝ q9 q2) q28) (@Cash.Proof.ajs ℝ _ _ _)) q37
     have q39 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q40 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q9 2) q39
     have q41 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (rexp w)) (@Cash.Proof.normAtom ℝ q9 q6) (@Cash.Proof.ajs ℝ _ _ _)
     let q42 := Cash.Proof.pre q6 1 Cash.Proof.eps
     have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q42) rfl
     let q44 := Cash.Proof.pre (rexp w) 1 Cash.Proof.eps
     have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q44) rfl
     have q46 := Cash.Proof.mulL _ _ _ _ _ _ q43 q45 (@Cash.Proof.aj ℝ _ _ _)
     have q47 := Eq.trans (@Cash.Rules.div_rule ℝ q9 (rexp w + q6) 2) (Cash.Proof.normMul _ _ _ _ _ q41 q40 q46)
     have q48 := @Cash.Proof.cLeaf ℝ q9 q42 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q49 := @Cash.Proof.cLeaf ℝ q9 q44 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q50 := Cash.Proof.both _ _ _ _ _ _ _ q48 q49 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q51 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q5) (Cash.Proof.normNeg _ _ _ q47 q50) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q53 := And.right (And.right (@Cash.Rules.abs_rule ℝ q9 q3))
     have q54 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q30 _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ q16 q30 q13 q27) (@Cash.Proof.ajs ℝ _ _ q30)) (And.left q53)
     have q55 := Eq.trans (@Cash.Rules.div_rule ℝ q9 q6 2) (@Cash.Proof.normMul ℝ _ q6 _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q6) (@Cash.Proof.invConst ℝ _ _ _ _ (@Cash.Proof.normNat ℝ q9 2) q39) q43)
     let q56 := |q3|
     let q57 := Cash.Proof.pre q56 1 Cash.Proof.eps
     have q58 := @Cash.Proof.cLeaf ℝ q9 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q59 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q56) q58
     let q60 := Cash.Proof.leaf ⟨1, 0, 1⟩ q42
     have q61 := @Cash.Proof.aj ℝ q9 q60 (Cash.Proof.leaf ⟨0, 1, 0⟩ q57)
     have q62 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q55 q59 q61) (cy a.2 l σ)
     have q63 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q9 2) q39
     have q64 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (rexp w)) q63 q45
     have q65 := Eq.trans (@Cash.Rules.div_rule ℝ q9 (rexp w) 2) q64
     let q66 := |q2|
     let q67 := Cash.Proof.pre q66 1 Cash.Proof.eps
     have q68 := @Cash.Proof.cLeaf ℝ q9 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q69 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q66) q68
     let q70 := Cash.Proof.leaf ⟨1, 0, 1⟩ q44
     let q71 := Cash.Proof.leaf ⟨0, 1, 0⟩ q67
     have q72 := Cash.Proof.normSub _ _ _ _ _ q65 q69 (@Cash.Proof.aj ℝ q9 q70 q71)
     have q73 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q72 (cx a.1 l σ)
     have q74 := Cash.Proof.hadd _ _ _ _ _ q62 q73 (@Cash.Proof.left1 ℝ _ q60 _ _ _ _ (@Cash.Proof.right1 ℝ _ q70 q71 _ _ _ (@Cash.Proof.ajs ℝ _ _ q71) (@Cash.Proof.aj ℝ _ q70 _)) (@Cash.Proof.aj ℝ _ q60 _))
     have q75 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q71 _ _ _ q71 q58 (@Cash.Proof.azr ℝ _ q71)) (@Cash.Proof.aj ℝ q9 q70 q71)
     let q76 := Cash.Proof.node q70 q71
     have q77 := Cash.Proof.left1 _ _ _ _ _ q75 (@Cash.Proof.aj ℝ q9 q30 q76)
     have q78 := @Cash.Proof.aj ℝ q9 q60 (Cash.Proof.node q30 q76)
     have q79 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q54 q74 (Cash.Proof.right1 _ _ _ _ _ q77 q78)
     have q81 := @Cash.Proof.cLeaf ℝ q9 q42 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q82 := Cash.Proof.both _ _ _ _ _ _ _ q19 q81 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q83 := @Cash.Proof.cLeaf ℝ q9 q44 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q84 := @Cash.Proof.right0 ℝ _ q70 q71 (Cash.Proof.leaf ⟨0, 1, 1⟩ q44) Cash.Proof.z q71 q83 (@Cash.Proof.azl ℝ q9 q71)
     let q85 := Cash.Proof.node q15 q71
     have q86 := @Cash.Proof.right1 ℝ _ q15 q76 (Cash.Proof.leaf ⟨0, 1, 1⟩ q44) q71 q85 q84 (@Cash.Proof.aj ℝ q9 q15 q71)
     have q87 := Cash.Proof.both _ _ _ _ _ _ _ q82 q86 (@Cash.Proof.azl ℝ q9 q85)
     have q92 := And.right (And.right (@Cash.Rules.abs_rule ℝ q9 q2))
     have q93 := @Cash.Proof.cLeaf ℝ q9 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q94 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNeg ℝ _ q2 q15 _ (@Cash.Proof.normAtom ℝ q9 q2) q28) q93
     have q95 := @Cash.Proof.ajs ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q67) q15
     have q96 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q66) q94 q95
     have q97 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q96 (And.left q92)
     have q98 := And.left (And.right (@Cash.Rules.abs_rule ℝ q9 q3))
     have q99 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q56 q3 _ q16 _ (@Cash.Proof.normAtom ℝ q9 q56) q13 (@Cash.Proof.ajs ℝ _ _ q16)) q98
     have q100 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q99 q74 (@Cash.Proof.right1 ℝ _ q60 _ _ _ _ (@Cash.Proof.left1 ℝ _ q16 _ _ q76 _ q75 (@Cash.Proof.aj ℝ _ q16 q76)) (@Cash.Proof.aj ℝ _ q60 _))
     have q106 := fun (q1 : ¬q5 ≤ (rexp w + q6) / 2) => have q52 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q51 (@Cash.Proof.negLE ℝ _ q5 _ q1) :); have q90 := (fun (q36 : Cash.Proof.Holds Cash.Proof.Kind.eq
       (Cash.Proof.node q22 q21)) => have q80 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q36 q79 (@Cash.Proof.both ℝ _ q22 q21 q60 _ _ _ _ (@Cash.Proof.aj ℝ _ q22 q60) (@Cash.Proof.both ℝ _ q16 q15 q30 q76 _ _ _ q27
       (@Cash.Proof.aj ℝ _ q15 q76) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q88 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q52 q80 q87 :); have q89 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q38 q88
       (@Cash.Proof.both ℝ _ _ _ q15 q71 _ _ _ (@Cash.Proof.cLeaf ℝ _ q14 _ _ rfl) q68 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) :); (Cash.Proof.hfalse q89 :) :); have q104 := (fun (q91 : Cash.Proof.Holds Cash.Proof.Kind.eq
       (Cash.Proof.node q22 q31)) => have q101 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q91 q100 (@Cash.Proof.both ℝ _ q22 q31 q60 _ _ _ _ (@Cash.Proof.aj ℝ _ q22 q60) (@Cash.Proof.both ℝ _ q30 _ q16 q76 _ _ _ q12
       (@Cash.Proof.aj ℝ _ _ q76) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q102 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q52 q101 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q82 (@Cash.Proof.right1 ℝ _ _ q76 _ q71 _ q84
       (@Cash.Proof.aj ℝ _ _ q71)) (@Cash.Proof.azl ℝ _ _)) :); have q103 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q97 q102 (@Cash.Proof.both ℝ _ q15 _ _ q71 _ _ _ q28 q68 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) :);
       (Cash.Proof.hfalse q103 :) :); (Or.elim (Or.imp q25 q34 (And.right q35)) q90 q104 :)
     exact Classical.byContradiction q106)
  have wide : exp w + exp (w+j) + T ≤ exp (w+j + 2*exp (-j)) := by
    rw [exp_add (w+j), exp_add, exp_neg]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := 2 * (rexp j)⁻¹
     let q4 := rexp q3
     let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q6 := Cash.Proof.pre (rexp j) 1 Cash.Proof.eps
     have q7 := Cash.Proof.preL (rexp w) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q6)
     have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
     have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp w)) (@Cash.Proof.normAtom ℝ q5 (rexp j)) q8
     have q10 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp w)) q9 (@Cash.Proof.ajs ℝ _ _ _)
     have q11 := Cash.Proof.normAdd _ _ _ _ _ q10 (@Cash.Proof.normAtom ℝ q5 T) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     let q12 := Cash.Proof.pre q4 1 Cash.Proof.eps
     have q13 := Cash.Proof.preL (rexp j) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q12)
     have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (rexp w) _ _ _ 1 q13) (@Eq.refl Bool true)
     have q15 := Cash.Proof.normMul _ _ _ _ _ q9 (@Cash.Proof.normAtom ℝ q5 q4) q14
     let q16 := Cash.Proof.pre (rexp w) 1 (Cash.Proof.pre (rexp j) 1 q12)
     have q17 := @Cash.Proof.cLeaf ℝ q5 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q18 := Cash.Proof.normSub _ _ _ _ _ q11 (Cash.Proof.normNeg _ _ _ q15 q17) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q20 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre T 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 T) q20
     let q22 := Cash.Proof.pre (rexp w) 1 Cash.Proof.eps
     let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
     let q24 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre T 1 Cash.Proof.eps)
     have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp w)) q21 (@Cash.Proof.aj ℝ q5 q23 q24)
     have q26 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q25 ht
     have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp w)) q27 (@Cash.Proof.azr ℝ q5 q23)
     have q29 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q28 (exp_pos w)
     have q30 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
     have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp j)) q27 q30
     have q32 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q31 (exp_pos j)
     let q33 := Cash.Proof.pre (rexp j)⁻¹ 1 Cash.Proof.eps
     have q34 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q33) rfl
     have q35 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 ((rexp j)⁻¹)) q34
     have q36 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ q33) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     have q37 := Cash.Proof.normAdd _ _ _ _ _ q35 (@Cash.Proof.normOne ℝ q5) q36
     have q38 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q39 := @Cash.Proof.cLeaf ℝ q5 q33 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q40 := Cash.Proof.both _ _ _ _ _ _ _ q38 q39 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) (Cash.Proof.normNeg _ _ _ q37 q40) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q42 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q41 (add_one_le_exp q3)
     have q43 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (rexp w) 1 q6)
     have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q43 rfl
     have q45 := Cash.Proof.mulR _ _ _ _ _ _ q44 q14 (@Cash.Proof.ajs ℝ _ _ _)
     have q46 := Cash.Proof.preL (rexp j) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q33)
     have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (Cash.Proof.preL (rexp w) _ _ _ 1 q46) (@Eq.refl Bool true)
     let q48 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp w) 1 q6))
     let q49 := Cash.Proof.pre (rexp j) 1 q33
     let q50 := Cash.Proof.pre (rexp w) 1 q49
     have q51 := @Cash.Proof.ajs ℝ q5 q48 (Cash.Proof.leaf ⟨0, 2, 0⟩ q50)
     have q52 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q29 q32 q8) q42 (Cash.Proof.mulR _ _ _ _ _ _ q45 q47 q51)
     have q53 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q26 q52 (@Cash.Proof.right1 ℝ _ _ q48 _ _ _ (@Cash.Proof.ajs ℝ _ _ q48) (@Cash.Proof.aj ℝ _ _ _))
     have q55 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q56 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp j)) q55
     have q57 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
     have q58 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q56 q57
     have q60 := fun (q54 : rexp j = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q58 q54
     have q62 := @Cash.Proof.cLeaf ℝ q5 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
     have q64 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp j)) (@Cash.Proof.normAtom ℝ q5 (rexp j)) (@Cash.Proof.normAtom ℝ q5 ((rexp j)⁻¹))
     have q65 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp j)) q64 q63
     have q66 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q49)
     have q67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q65 q62) q66
     have q69 := fun (q61 : rexp j * (rexp j)⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q67 q61
     have q70 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 (rexp j)))
     have q72 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q74 := fun (q71 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q71 q32 q72)
     have q75 := Or.resolve_left (Or.imp q60 q69 (And.right (And.right q70))) q74
     have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q22) rfl
     have q77 := @Cash.Proof.preR ℝ _ (rexp w) q49 Cash.Proof.eps q49 1 (@Cash.Proof.epsR ℝ q5 q49)
     have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q77 (@Eq.refl Bool true)
     have q79 := @Cash.Proof.ajs ℝ q5 q23 (Cash.Proof.leaf ⟨0, 1, 0⟩ q50)
     have q80 := Cash.Proof.heqMul _ _ _ q75 (Cash.Proof.mulL _ _ _ _ _ _ q76 q78 q79)
     have q81 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q50) (@Eq.refl Bool true)
     have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q22) rfl
     have q83 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ q50) (Cash.Proof.leaf ⟨0, 2, 0⟩ q22)
     have q84 := Cash.Proof.heqMul _ _ _ q80 (Cash.Proof.mulL _ _ _ _ _ _ q81 q82 q83)
     have q85 := @Cash.Proof.cLeaf ℝ q5 q50 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q86 := @Cash.Proof.aLeaf ℝ q5 q22 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
     have q87 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q22) q24
     let q88 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q22) q24
     have q89 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q86 q87) (@Cash.Proof.aj ℝ q5 q48 q88)
     have q90 := Cash.Proof.both _ _ _ _ _ _ _ q85 q89 (@Cash.Proof.azl ℝ q5 (Cash.Proof.node q48 q88))
     have q91 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q53 q84 q90
     have q93 := fun (q1 : ¬rexp w + rexp w * rexp j + T ≤ rexp w * rexp j * q4) => have q19 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
       have q92 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q19 q91 (@Cash.Proof.both ℝ _ _ _ q48 q88 _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q16 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _
       (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.both ℝ _ q23 _ _ q24 _ _ _ (@Cash.Proof.cLeaf ℝ _ q22 _ _ (@Eq.refl Bool true)) q20 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :);
       (Cash.Proof.hfalse q92 :)
     exact Classical.byContradiction q93)
  let gain p (v : FinEmb F p) :=
    ∑ i ∈ t, m i * (m j : ℝ) * slice ι c (b i) (b j) v (σ i) (σ j)
  obtain ⟨k,carry,hv,h0,hpot⟩ := cuts d (f-g) r.pos.le _ _ gain
    (sale_ready ι σ r d f g tf tg) bd ⟨T,safe,wide⟩
  obtain ⟨z,hz,_⟩ := k.image_batch f
  refine ⟨z.batch,hz.cube (fun a => cx a.1),?_,?_⟩
  · intro i hi
    apply hz.tagged
    intro l
    rcases Finset.mem_insert.mp hi with e | hi
    · subst i
      exact ((tg l).carry (carry.comp fun a => g a l)).of_vanish_sub (hv.comp fun v => v l)
    exact (tf i hi l).carry (carry.comp fun a => f a l)
  have he : k.e ≤ k.H f := by
    rw [← add_zero (k.H f), ← h0]
    refine H_pair k id _ _ fun a b h h' => Prod.ext (x.inj h) (y.inj ?_)
    change f a - _ = f b - _ at h'
    rwa [h, sub_right_inj] at h'
  have sum : (∑ p ∈ c.unram K, 𝔼 v, gain p v) =
      ∑ i ∈ t, m i * (m j : ℝ) * saving ι c (b i) (b j) (σ i) (σ j) := by
    unfold gain saving
    (suffices q0 : ∀ (i : ℝ), @Eq ℝ (∑ i_1 ∈ Cut.unram c K, 𝔼 i_2 : FinEmb F i_1, Nat.cast (m i) * Nat.cast (m j) * slice ι c (b i) (b j) i_2 (σ i) (σ j)) (@HMul.hMul ℝ ℝ ℝ _ (Nat.cast (m i) * Nat.cast (m j)) (@Finset.sum Nat.Primes ℝ _
       (Cut.unram c K) (fun (p : Nat.Primes) => @Finset.expect (FinEmb F p) ℝ _ (@Algebra.toModule (ℚ≥0) ℝ instCommSemiringNNRat semiring (@DivisionSemiring.toNNRatAlgebra ℝ _ saving._proof_1)) (@Finset.univ (FinEmb F p)
       (@Embeddings.instFintypeRingHom F _ (Cp p) (@UniformSpace.Completion.instField (PadicAlgCl p.val) _ _ (saving._proof_2 p) (saving._proof_3 p) (saving._proof_4 p)) (saving._proof_6 p) _)) (fun v => slice ι c (b i) (b j) v (σ i)
       (σ j))))) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3 qi4 qi5 _ _ _ _ _ _
        have q5 := @FloorSemiring.instCharZero ℝ semiring partialOrder FloorRing.toFloorSemiring
        have q12 := fun (q1 : Nat.Primes) => have q4 := (fun (q2 : FinEmb F q1) => @Sums.self ℝ instField ℝ (Finset.sum t) (sumSummator t) (fun i => Nat.cast (m i) * Nat.cast (m j) * slice ι c (b i) (b j) q2 (σ i) (σ j)) True.intro :);
          have q6 := (primeFact q1 :); have q7 := (@Valued.isTopologicalDivisionRing (PadicAlgCl q1.val) ((AlgebraicClosure.instField ℚ_[q1.val]).toDivisionRing) NNReal NNReal.instLinearOrderedCommGroupWithZero
          (PadicAlgCl.valued q1.val) :); have q8 := (@Valued.completable (PadicAlgCl q1.val) (AlgebraicClosure.instField ℚ_[q1.val]) NNReal NNReal.instLinearOrderedCommGroupWithZero (PadicAlgCl.valued q1.val) :);
          have q9 := (@Valued.toIsUniformAddGroup (PadicAlgCl q1.val) ((AlgebraicClosure.instField ℚ_[q1.val]).toDivisionRing.toRing) NNReal NNReal.instLinearOrderedCommGroupWithZero (PadicAlgCl.valued q1.val) :);
          have q10 := (@PadicComplex.charZero _ q6 :); (@Sums.exchange _ _ _ _ _ _ (Finset.expect Finset.univ) (exchangeExpect (Finset.sum t) Finset.univ) _ _ q4 True.intro :)
        have q13 := @Sums.exchange _ _ _ _ _ _ (Finset.sum (Cut.unram c K)) (exchangeSum (Finset.sum t) (Cut.unram c K)) _ _ q12 True.intro
        exact @Sums.pointwise _ _ _ _ _ _ false (sumEq t) _ _ _ _ q13 (@Sums.self ℝ _ ℝ _ _ _ True.intro) True.intro q0))
    intro
    (suffices q0 : (by rename_i qi1 qi2 qi3 qi4 qi5 _ _ _ _ _ _ qi6; exact (∀ (i : Nat.Primes), @Eq ℝ (𝔼 i_1 : FinEmb F i, Nat.cast (m qi6) * Nat.cast (m j) * slice ι c (b qi6) (b j) i_1 (σ qi6) (σ j)) (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ
                         (@Distrib.toMul ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (Nat.cast (m qi6) * Nat.cast (m j)) (@Finset.expect (FinEmb F i) ℝ _ (@Algebra.toModule
                         (ℚ≥0) ℝ instCommSemiringNNRat semiring (@DivisionSemiring.toNNRatAlgebra ℝ _ saving._proof_1)) (@Finset.univ (FinEmb F i) (@Embeddings.instFintypeRingHom F _ (Cp i) (@UniformSpace.Completion.instField
                         (PadicAlgCl i.val) _ _ (saving._proof_2 i) (saving._proof_3 i) (saving._proof_4 i)) (saving._proof_6 i) _)) (fun v => slice ι c (b qi6) (b j) v (σ qi6) (σ j))))) : Prop) from (by
        rename_i qi1 qi2 qi3 qi4 qi5 _ _ _ _ _ _ qi6
        set_option backward.isDefEq.respectTransparency false in
        exact @Sums.pointwise _ _ _ _ _ _ false (sumEq (Cut.unram c K)) _ _ _ _ (@Sums.self ℝ _ _ _ _ _ True.intro) (@Sums.mul_left ℝ _ _ _ _ _ _ _ (@Sums.self ℝ _ _ _ _ _ True.intro)) True.intro q0)); intro; 
                      (suffices q0 : (by rename_i qi1 qi2 qi3 qi4 qi5 _ _ _ _ _ _ qi6 qi7; exact (∀ (i : FinEmb F qi7), @Eq ℝ (Nat.cast (m qi6) * Nat.cast (m j) * slice ι c (b qi6) (b j) i (σ qi6) (σ j)) (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ
                                           (@Distrib.toMul ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (Nat.cast (m qi6) * Nat.cast (m j)) (slice ι c (b qi6) (b j) i (σ qi6) (σ j)))) : Prop) from (by
                          rename_i qi1 qi2 qi3 qi4 qi5 _ _ _ _ _ _ qi6 qi7
                          set_option backward.isDefEq.respectTransparency false in
                          have q1 := @FloorSemiring.instCharZero ℝ semiring partialOrder FloorRing.toFloorSemiring
                          have q2 := primeFact qi7
                          have q3 := @Valued.isTopologicalDivisionRing (PadicAlgCl qi7.val) ((AlgebraicClosure.instField ℚ_[qi7.val]).toDivisionRing) NNReal NNReal.instLinearOrderedCommGroupWithZero (PadicAlgCl.valued qi7.val)
                          have q4 := @Valued.completable (PadicAlgCl qi7.val) (AlgebraicClosure.instField ℚ_[qi7.val]) NNReal NNReal.instLinearOrderedCommGroupWithZero (PadicAlgCl.valued qi7.val)
                          have q5 := @Valued.toIsUniformAddGroup (PadicAlgCl qi7.val) ((AlgebraicClosure.instField ℚ_[qi7.val]).toDivisionRing.toRing) NNReal NNReal.instLinearOrderedCommGroupWithZero (PadicAlgCl.valued qi7.val)
                          have q6 := @PadicComplex.charZero _ q2
                          have q7 := @Embeddings.instNonemptyRingHom _ _ _ _ q6 qi2 (@PadicComplex.isAlgClosed _ q2)
                          have q8 := @instHasMemberUnivOfNonempty _ _ q7
                          exact @Sums.pointwise _ _ _ _ _ _ false (expectEq Finset.univ) _ _ _ _ (@Sums.self ℝ _ _ _ _ _ True.intro) (@Sums.mul_left ℝ _ _ _ _ _ _ _ (@Sums.self ℝ _ _ _ _ _ True.intro)) True.intro q0)); intro; rfl
  rw [sum] at hpot
  have hd : pot s d ≤ pot s x.desk + pot s y.desk := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 _ _ qi4 _ _ _ _ _
     have q2 := @Desk.e_pair _ _ qi2 _ _ x.α y.α (@Laws.toGrading _ _ qi2 _ _ qi4) x.desk y.desk
     let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q4 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Desk.e x.desk)) (@Cash.Proof.normAtom ℝ q3 (Desk.e y.desk)) (@Cash.Proof.aj ℝ _ _ _)
     have q5 := @Laws.toGrading _ _ qi2 _ _ qi4
     have q6 := @Cash.Proof.normAtom ℝ q3 (Desk.e (Desk.pair x.desk y.desk))
     let q7 := Cash.Proof.pre (Desk.e (Desk.pair x.desk y.desk)) 1 Cash.Proof.eps
     have q8 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q9 := Cash.Proof.pre (Desk.e y.desk) 1 Cash.Proof.eps
     let q10 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
     have q11 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) q10
     let q12 := Cash.Proof.pre (Desk.e x.desk) 1 Cash.Proof.eps
     have q13 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (Cash.Proof.node q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9))
     have q14 := Cash.Proof.normSub _ _ _ _ _ q4 (Cash.Proof.normNeg _ _ _ q6 q8) (Cash.Proof.left1 _ _ _ _ _ q11 q13)
     have q15 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.eq _ _ _ q14 q2
     have q16 := Cash.Proof.preR s _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q12)
     have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
     have q18 := Cash.Proof.preR s _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q9)
     have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
     have q20 := @Cash.Proof.preR ℝ _ s q7 Cash.Proof.eps q7 1 (@Cash.Proof.epsR ℝ q3 q7)
     have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q20 (@Eq.refl Bool true)
     let q22 := Cash.Proof.pre s 1 q7
     let q23 := Cash.Proof.leaf ⟨0, 1, 0⟩ q22
     let q24 := Cash.Proof.pre s 1 q9
     let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
     have q26 := Cash.Proof.mulL _ _ _ _ _ _ q21 q19 (@Cash.Proof.aj ℝ q3 q23 q25)
     have q27 := Cash.Proof.mulL _ _ _ _ _ _ q17 q26 (@Cash.Proof.aj ℝ _ _ _)
     let q28 := Cash.Proof.pre s 1 q12
     have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q28) rfl
     have q30 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q22) (@Eq.refl Bool true)
     have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q24) rfl
     let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
     let q33 := Cash.Proof.leaf ⟨0, 1, 0⟩ q24
     have q34 := Cash.Proof.mulL _ _ _ _ _ _ q30 q31 (@Cash.Proof.aj ℝ q3 q32 q33)
     have q35 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q28) (Cash.Proof.node q32 q33)
     have q36 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q15 q27) (Cash.Proof.mulL _ _ _ _ _ _ q29 q34 q35)
     let q37 := Desk.ht (Desk.pair x.desk y.desk)
     have q38 := @Cash.Proof.preL ℝ _ s Cash.Proof.eps q7 q7 1 (@Cash.Proof.epsL ℝ q3 q7)
     have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 (@Eq.refl Bool true)
     have q40 := @Cash.Proof.normMul ℝ _ s (Desk.e (Desk.pair x.desk y.desk)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) q32 (@Cash.Proof.normAtom ℝ q3 s) q6 q39
     have q41 := @Cash.Proof.cLeaf ℝ q3 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q42 := @Cash.Proof.normNeg ℝ _ (s * Desk.e d) q32 q23 q40 q41
     have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q37) q42 (@Cash.Proof.aj ℝ _ _ q23)
     have q44 := Cash.Proof.preL s _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q12)
     have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
     have q46 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 s) (@Cash.Proof.normAtom ℝ q3 (Desk.e x.desk)) q45
     have q47 := @Cash.Proof.cLeaf ℝ q3 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q48 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Desk.ht x.desk)) (Cash.Proof.normNeg _ _ _ q46 q47) (@Cash.Proof.ajs ℝ _ _ _)
     have q49 := Cash.Proof.preL s _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q9)
     have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
     have q51 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 s) (@Cash.Proof.normAtom ℝ q3 (Desk.e y.desk)) q50
     have q52 := @Cash.Proof.cLeaf ℝ q3 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q53 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Desk.ht y.desk)) (Cash.Proof.normNeg _ _ _ q51 q52) (@Cash.Proof.ajs ℝ _ _ q33)
     have q54 := Cash.Proof.normAdd _ _ _ _ _ q48 q53 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q33 _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ q33 _)) (@Cash.Proof.aj ℝ _ _ _))
     have q55 := @Cash.Proof.cLeaf ℝ q3 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q56 := @Cash.Proof.cLeaf ℝ q3 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q57 := Cash.Proof.pre (Desk.ht x.desk) 1 Cash.Proof.eps
     have q58 := @Cash.Proof.cLeaf ℝ q3 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q59 := Cash.Proof.pre (Desk.ht y.desk) 1 Cash.Proof.eps
     have q60 := @Cash.Proof.cLeaf ℝ q3 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q61 := Cash.Proof.both _ _ _ _ _ _ _ q58 q60 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q62 := Cash.Proof.both _ _ _ _ _ _ _ q56 q61 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q63 := Cash.Proof.both _ _ _ _ _ _ _ q55 q62 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q64 := Cash.Proof.normNeg (pot s x.desk + (Desk.ht y.desk - s * Desk.e y.desk)) _ _ q54 q63
     have q65 := Cash.Proof.normSub _ _ _ _ _ q43 q64 (@Cash.Proof.both ℝ _ _ q23 _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.right0 ℝ _ q25 _ q23 _ _ (@Cash.Proof.aj ℝ q3 q23 q25) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have q67 := @Desk.ht_pair _ _ qi2 _ _ x.α y.α q5 x.desk y.desk
     have q68 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Desk.ht x.desk)) (@Cash.Proof.normAtom ℝ q3 (Desk.ht y.desk)) (@Cash.Proof.aj ℝ _ _ _)
     have q69 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre q37 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q70 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q37) q69
     have q71 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q57) (Cash.Proof.leaf ⟨1, 0, 0⟩ q59)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q37 1 Cash.Proof.eps))
     have q72 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q68 q70 q71) q67
     let q73 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
     have q74 := Cash.Proof.left1 _ _ _ _ _ q69 (@Cash.Proof.azr ℝ q3 q73)
     have q75 := @Cash.Proof.cLeaf ℝ q3 q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q76 := @Cash.Proof.cLeaf ℝ q3 q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q77 := Cash.Proof.both _ _ _ _ _ _ _ q75 q76 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     let q78 := Cash.Proof.node q23 q25
     have q79 := Cash.Proof.left1 _ _ _ _ _ q77 (@Cash.Proof.azr ℝ q3 q78)
     have q80 := Cash.Proof.both _ _ _ _ _ _ _ q74 q79 (@Cash.Proof.aj ℝ q3 q73 q78)
     have q82 := fun (q1 : ¬pot s d ≤ pot s x.desk + pot s y.desk) => have q66 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q65 (Cash.Proof.negLE _ _ _ q1) :); have q81 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q36
       (Cash.Proof.hadd _ _ _ _ _ q66 q72 q80) (@Cash.Proof.both ℝ _ _ _ q73 q78 _ _ _ q55 (@Cash.Proof.both ℝ _ q32 q33 q23 q25 _ _ _ q41 q56 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :);
       (Cash.Proof.hfalse q81 :)
     exact Classical.byContradiction q82)
  have n : 0 < (Fintype.card I : ℝ) := by positivity
  have scale (u : Batch.On P K I) :
      (Fintype.card I : ℝ) * point s u.batch = pot s u.desk := by
    change (Fintype.card I : ℝ) * (u.desk.ht / Fintype.card I - s * (u.desk.e / Fintype.card I)) = _
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 _ _ _ _ _ qi4 _ _
     let q2 : ℝ := Nat.cast (Fintype.card I)
     let q3 := Desk.ht u.desk
     let q4 := s * (Desk.e u.desk / q2)
     let q5 := q2 * (q3 / q2 - q4)
     let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q8 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q9 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) q9
     let q11 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
     have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q10 (@Cash.Proof.azl ℝ q7 q11)
     have q14 := fun (q6 : q2 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q12 q6
     let q16 := q2⁻¹
     let q17 := Cash.Proof.pre q16 1 Cash.Proof.eps
     have q18 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q17)
     have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
     have q20 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) (@Cash.Proof.normAtom ℝ q7 q16) q19
     have q21 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre q2 1 q17) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q7) (Cash.Proof.normNeg _ _ _ q20 q21) (@Cash.Proof.aj ℝ _ _ _)
     have q24 := fun (q15 : q2 * q16 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q22 q15
     have q25 := And.right (And.right (@Cash.Rules.inv_rule ℝ q7 q2))
     have q27 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) n
     have q28 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q30 := fun (q26 : Cash.Proof.Holds Cash.Proof.Kind.eq q11) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q26 q27 q28)
     have q31 := Or.resolve_left (Or.imp q14 q24 (And.right (And.right q25))) q30
     have q32 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q17)
     have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q32) (@Eq.refl Bool true)
     let q34 := Cash.Proof.pre (Desk.e u.desk) 1 Cash.Proof.eps
     let q35 := Cash.Proof.pre s 1 q34
     have q36 := Cash.Proof.preL q16 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q35)
     have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q36) (@Eq.refl Bool true)
     have q38 := Cash.Proof.mulR _ _ _ _ _ _ q33 q37 (@Cash.Proof.ajs ℝ _ _ _)
     let q39 := Cash.Proof.pre q3 1 Cash.Proof.eps
     have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q39) rfl
     have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q7 q35) rfl
     have q42 := Cash.Proof.mulR _ _ _ _ _ _ q40 q41 (@Cash.Proof.aj ℝ _ _ _)
     let q43 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q39) (Cash.Proof.leaf ⟨0, 1, 0⟩ q35)
     let q44 := Cash.Proof.pre q16 1 q35
     let q45 := Cash.Proof.pre q2 1 q44
     let q46 := Cash.Proof.leaf ⟨1, 0, 0⟩ q45
     let q47 := Cash.Proof.pre q3 1 q17
     let q48 := Cash.Proof.pre q2 1 q47
     let q49 := Cash.Proof.leaf ⟨0, 1, 0⟩ q48
     let q50 := Cash.Proof.node q46 q49
     have q51 := Cash.Proof.mulL _ _ _ _ _ _ q42 q38 (@Cash.Proof.aj ℝ q7 q43 q50)
     have q53 := Cash.Proof.preL s _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q34)
     have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
     have q55 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 s) (@Cash.Proof.normAtom ℝ q7 (Desk.e u.desk)) q54
     have q56 := @Cash.Proof.cLeaf ℝ q7 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) (Cash.Proof.normNeg _ _ _ q55 q56) (@Cash.Proof.aj ℝ _ _ _)
     have q58 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q17)
     have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 rfl
     have q60 := @Cash.Proof.normMul ℝ _ q3 q16 (Cash.Proof.leaf ⟨1, 0, 0⟩ q39) (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (Cash.Proof.leaf ⟨1, 0, 0⟩ q47) (@Cash.Proof.normAtom ℝ q7 q3) (@Cash.Proof.normAtom ℝ q7 q16) q59
     have q61 := Cash.Proof.preR q16 _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q34)
     have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
     have q63 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Desk.e u.desk)) (@Cash.Proof.normAtom ℝ q7 q16) q62
     have q64 := Eq.trans (@Cash.Rules.div_rule ℝ q7 (Desk.e u.desk) q2) q63
     have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q16 _ _ _ 1 q53) rfl
     have q66 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 s) q64 q65
     have q67 := @Cash.Proof.cLeaf ℝ q7 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q68 := @Cash.Proof.normNeg ℝ _ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q44) (Cash.Proof.leaf ⟨0, 1, 0⟩ q44) q66 q67
     have q69 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 q3 q2) q60) q68 (@Cash.Proof.aj ℝ _ _ _)
     have q70 := @Cash.Proof.preL ℝ _ q2 Cash.Proof.eps q47 q47 1 (@Cash.Proof.epsL ℝ q7 q47)
     have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 (@Eq.refl Bool true)
     have q72 := @Cash.Proof.preL ℝ _ q2 Cash.Proof.eps q44 q44 1 (@Cash.Proof.epsL ℝ q7 q44)
     have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q72 (@Eq.refl Bool true)
     let q74 := Cash.Proof.leaf ⟨1, 0, 0⟩ q48
     let q75 := Cash.Proof.leaf ⟨0, 1, 0⟩ q45
     have q76 := Cash.Proof.mulR _ _ _ _ _ _ q71 q73 (@Cash.Proof.ajs ℝ q7 q74 q75)
     have q77 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) q69 q76
     have q78 := @Cash.Proof.cLeaf ℝ q7 q45 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q79 := @Cash.Proof.cLeaf ℝ q7 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q80 := @Cash.Proof.both ℝ _ q75 q74 q46 q49 Cash.Proof.z Cash.Proof.z Cash.Proof.z q78 q79 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     let q81 := Cash.Proof.node q75 q74
     have q82 := Cash.Proof.normSub _ _ _ _ _ q57 (@Cash.Proof.normNeg ℝ _ q5 q81 q50 q77 q80) (@Cash.Proof.aj ℝ q7 q43 q50)
     have q83 := fun (q52 : Cash.Proof.cmp Cash.Proof.Kind.gt q5 (pot s u.desk)) => Cash.Proof.certify _ _ _ _ q82 q52
     have q85 := @Cash.Proof.cLeaf ℝ q7 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q86 := @Cash.Proof.cLeaf ℝ q7 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q87 := Cash.Proof.both _ _ _ _ _ _ _ q85 q86 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     let q88 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q39) (Cash.Proof.leaf ⟨1, 0, 0⟩ q35)
     have q89 := Cash.Proof.normSub _ _ _ _ _ q77 (Cash.Proof.normNeg _ _ _ q57 q87) (@Cash.Proof.ajs ℝ q7 q81 q88)
     have q90 := fun (q84 : Cash.Proof.cmp Cash.Proof.Kind.gt (pot s u.desk) q5) => Cash.Proof.certify _ _ _ _ q89 q84
     have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q45) (@Eq.refl Bool true)
     have q93 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q48) (@Eq.refl Bool true)
     have q94 := @Cash.Proof.mulL ℝ _ q46 q49 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q75 q74 q81 q92 q93 (@Cash.Proof.aj ℝ q7 q75 q74)
     have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q39) rfl
     have q96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q35) rfl
     have q97 := Cash.Proof.mulL _ _ _ _ _ _ q95 q96 (@Cash.Proof.aj ℝ _ _ _)
     have q98 := Cash.Proof.mulL _ _ _ _ _ _ q97 q94 (@Cash.Proof.aj ℝ q7 q88 q81)
     have q99 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q31 q51) q98
     have q100 := @Cash.Proof.cLeaf ℝ q7 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q101 := @Cash.Proof.cLeaf ℝ q7 q48 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q102 := Cash.Proof.both _ _ _ _ _ _ _ q100 q101 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q103 := @Cash.Proof.both ℝ _ q43 q50 q88 q81 Cash.Proof.z Cash.Proof.z Cash.Proof.z q87 q102 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q105 := fun (q91 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q43 q50)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q91 q99 q103)
     have q108 := fun (q1 : ¬q5 = pot s u.desk) => have q106 := (Or.resolve_left (Or.imp q83 q90 (Cash.Proof.neCases _ _ _ q1)) q105 :); have q107 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q31 q51) q106 q103 :);
       (Cash.Proof.hfalse q107 :)
     exact Classical.byContradiction q108)
  have hz' : Fintype.card I * point s z.batch ≤ pot s k := by
    have : (Fintype.card I : ℝ) * z.batch.e = k.H f := by (set_option backward.isDefEq.respectTransparency false in
                                                           rename_i qi1 qi2 qi3 _ _ _ _ _ qi4 qi5 _
                                                           let q2 : ℝ := Nat.cast (Fintype.card I)
                                                           let q3 := q2 * Batch.e (Batch.On.batch z)
                                                           let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                           let q6 := Desk.H k fun a => x.signal a.1
                                                           have q7 := @Cash.Proof.normAtom ℝ q5 (Batch.e (Batch.On.batch z))
                                                           let q8 := Cash.Proof.pre (Batch.e (Batch.On.batch z)) 1 Cash.Proof.eps
                                                           have q9 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q8)
                                                           have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
                                                           have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q7 q10
                                                           let q12 := Cash.Proof.pre q2 1 q8
                                                           have q13 := @Cash.Proof.cLeaf ℝ q5 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q6) (Cash.Proof.normNeg _ _ _ q11 q13) (@Cash.Proof.aj ℝ _ _ _)
                                                           have q15 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 (Desk.H k f)) => Cash.Proof.certify _ _ _ _ q14 q4
                                                           let q17 := Cash.Proof.pre q6 1 Cash.Proof.eps
                                                           have q18 := @Cash.Proof.cLeaf ℝ q5 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q6) q18
                                                           let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                                           let q21 := Cash.Proof.leaf ⟨0, 1, 0⟩ q17
                                                           have q22 := Cash.Proof.normSub _ _ _ _ _ q11 q19 (@Cash.Proof.ajs ℝ q5 q20 q21)
                                                           have q23 := fun (q16 : Cash.Proof.cmp Cash.Proof.Kind.gt (Desk.H k f) q3) => Cash.Proof.certify _ _ _ _ q22 q16
                                                           let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
                                                           let q26 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                                                           let q28 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                                           have q29 := @Cash.Proof.cLeaf ℝ q5 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q29
                                                           let q31 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
                                                           have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q30 (@Cash.Proof.azl ℝ q5 q31)
                                                           have q34 := fun (q27 : q2 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q32 q27
                                                           let q36 := q2⁻¹
                                                           let q37 := Cash.Proof.pre q36 1 Cash.Proof.eps
                                                           have q38 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q37)
                                                           have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
                                                           have q40 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 q36) q39
                                                           have q41 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q2 1 q37) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q40 q41) (@Cash.Proof.aj ℝ _ _ _)
                                                           have q44 := fun (q35 : q2 * q36 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q42 q35
                                                           have q45 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q2))
                                                           have q47 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q5)
                                                             (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) n
                                                           have q48 := @Cash.Proof.cLeaf ℝ q5 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                           have q50 := fun (q46 : Cash.Proof.Holds Cash.Proof.Kind.eq q31) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q46 q47 q48)
                                                           have q51 := Or.resolve_left (Or.imp q34 q44 (And.right (And.right q45))) q50
                                                           have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q17) (@Eq.refl Bool true)
                                                           have q53 := Cash.Proof.preR q6 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q37)
                                                           have q54 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q53) (@Eq.refl Bool true)
                                                           let q55 := Cash.Proof.pre q6 1 q37
                                                           let q56 := Cash.Proof.pre q2 1 q55
                                                           let q57 := Cash.Proof.leaf ⟨0, 1, 0⟩ q56
                                                           have q58 := Cash.Proof.mulL _ _ _ _ _ _ q52 q54 (@Cash.Proof.aj ℝ q5 q25 q57)
                                                           have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 q12) (@Eq.refl Bool true)
                                                           have q60 := Cash.Proof.preR (Batch.e (Batch.On.batch z)) _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q37)
                                                           have q61 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q2 _ _ _ 1 1 q60) (@Eq.refl Bool true)
                                                           let q62 := Cash.Proof.pre q2 2 (Cash.Proof.pre (Batch.e (Batch.On.batch z)) 1 q37)
                                                           have q63 := @Cash.Proof.aj ℝ q5 q26 (Cash.Proof.leaf ⟨1, 0, 0⟩ q62)
                                                           have q64 := Cash.Proof.mulR _ _ _ _ _ _ q58 (Cash.Proof.mulL _ _ _ _ _ _ q59 q61 q63) (@Cash.Proof.aj ℝ _ _ _)
                                                           have q65 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q37)
                                                           have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 rfl
                                                           let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
                                                           have q68 := @Cash.Proof.normMul ℝ _ q6 q36 q25 (Cash.Proof.leaf ⟨1, 0, 0⟩ q37) q67 (@Cash.Proof.normAtom ℝ q5 q6) (@Cash.Proof.normAtom ℝ q5 q36) q66
                                                           have q69 := Eq.trans (@Cash.Rules.div_rule ℝ q5 (Desk.H k f) q2) q68
                                                           have q70 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q71 := @Cash.Proof.ajs ℝ q5 q67 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
                                                           have q72 := Cash.Proof.normSub _ _ _ _ _ q69 (Cash.Proof.normNeg _ _ _ q7 q70) q71
                                                           have q73 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q72 (@Batch.Out.e _ _ qi2 _ _ _ _ _ _ _ _ _ _ _ hz)
                                                           have q74 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
                                                           have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q55) (@Eq.refl Bool true)
                                                           let q76 := Cash.Proof.leaf ⟨0, 1, 0⟩ q55
                                                           have q77 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) q76
                                                           have q78 := Cash.Proof.heqMul _ _ _ q73 (Cash.Proof.mulL _ _ _ _ _ _ q74 q75 q77)
                                                           have q79 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q8)
                                                           have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q79 rfl
                                                           have q81 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q55)
                                                           have q82 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q81 rfl
                                                           have q83 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) q76 (Cash.Proof.leaf ⟨1, 0, 0⟩ q28) q20 q57 (Cash.Proof.node q57 q20) q80 q82 (@Cash.Proof.ajs ℝ q5 q20 q57)
                                                           have q84 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q56) (@Eq.refl Bool true)
                                                           have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q12) (@Eq.refl Bool true)
                                                           let q86 := Cash.Proof.leaf ⟨1, 0, 0⟩ q56
                                                           have q87 := Cash.Proof.mulL _ _ _ _ _ _ q84 q85 (@Cash.Proof.aj ℝ q5 q86 q26)
                                                           have q88 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q78 q83) q87
                                                           have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q12) rfl
                                                           have q90 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB q2 _ _ _ 1 1 q60) rfl
                                                           let q91 := Cash.Proof.leaf ⟨0, 1, 0⟩ q62
                                                           have q92 := Cash.Proof.mulL _ _ _ _ _ _ q89 q90 (@Cash.Proof.aj ℝ q5 q20 q91)
                                                           have q93 := @Cash.Proof.cLeaf ℝ q5 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                           have q94 := @Cash.Proof.right0 ℝ _ q20 q91 q26 Cash.Proof.z q91 q93 (@Cash.Proof.azl ℝ q5 q91)
                                                           have q95 := @Cash.Proof.left1 ℝ _ q86 q26 (Cash.Proof.node q20 q91) q91 (Cash.Proof.node q86 q91) q94 (@Cash.Proof.aj ℝ q5 q86 q91)
                                                           have q96 := Cash.Proof.hadd _ _ _ _ _ q88 (Cash.Proof.heqMul _ _ _ q51 q92) q95
                                                           have q97 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q51 q64) q96 (@Cash.Proof.both ℝ _ _ _ q86 q91 q25 q26 _ (@Cash.Proof.left1 ℝ _ q25 q57 q86 _ q25
                                                             (@Cash.Proof.cLeaf ℝ _ q56 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q25)) (@Cash.Proof.left1 ℝ _ q26 _ q91 _ q26 (@Cash.Proof.cLeaf ℝ _ q62 _ _ (@Eq.refl Bool true))
                                                             (@Cash.Proof.azr ℝ _ q26)) (@Cash.Proof.aj ℝ _ q25 q26))
                                                           have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q17) (@Eq.refl Bool true)
                                                           have q99 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q12) rfl
                                                           have q100 := @Cash.Proof.mulL ℝ _ q25 q26 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q21 q20 (Cash.Proof.node q21 q20) q98 q99 (@Cash.Proof.aj ℝ q5 q21 q20)
                                                           have q101 := Cash.Proof.both _ _ _ _ _ _ _ q18 q93 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                           have q103 := fun (q24 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q25 q26)) => have q102 := (Cash.Proof.hadd _ _ _ _ _ q24 (Cash.Proof.heqMul _ _ _ q97 q100) q101 :);
                                                             (Cash.Proof.hfalse q102 :)
                                                           have q105 := @Cash.Proof.cLeaf ℝ q5 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                           have q106 := Cash.Proof.both _ _ _ _ _ _ _ q105 q13 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                           have q108 := fun (q1 : ¬q3 = Desk.H k f) => have q104 := (Or.resolve_left (Or.imp q15 q23 (Cash.Proof.neCases _ _ _ q1)) q103 :);
                                                             have q107 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q104 q97 q106 :); (Cash.Proof.hfalse q107 :)
                                                           exact Classical.byContradiction q108)
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4 _ _ _ _ qi5 qi6 _
     let q2 : ℝ := Nat.cast (Fintype.card I)
     let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q5 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q6 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q6
     let q8 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
     have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q7 (@Cash.Proof.azl ℝ q4 q8)
     have q11 := fun (q3 : q2 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q9 q3
     let q13 := Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps
     have q14 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q13)
     have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
     have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 (q2⁻¹)) q15
     let q17 := Cash.Proof.pre q2 1 q13
     have q18 := @Cash.Proof.cLeaf ℝ q4 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (Cash.Proof.normNeg _ _ _ q16 q18) (@Cash.Proof.aj ℝ _ _ _)
     have q21 := fun (q12 : q2 * q2⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q19 q12
     have q22 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 q2))
     have q24 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) n
     have q25 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q27 := fun (q23 : Cash.Proof.Holds Cash.Proof.Kind.eq q8) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q23 q24 q25)
     have q28 := Or.resolve_left (Or.imp q11 q21 (And.right (And.right q22))) q27
     let q29 := Cash.Proof.pre (Desk.ht k) 1 Cash.Proof.eps
     have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q29) rfl
     have q31 := @Cash.Proof.preR ℝ _ (Desk.ht k) q17 Cash.Proof.eps q17 1 (@Cash.Proof.epsR ℝ q4 q17)
     have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q31 (@Eq.refl Bool true)
     let q33 := Cash.Proof.pre (Desk.ht k) 1 q17
     have q34 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q29) (Cash.Proof.leaf ⟨0, 1, 0⟩ q33)
     have q35 := Cash.Proof.heqMul _ _ _ q28 (Cash.Proof.mulL _ _ _ _ _ _ q30 q32 q34)
     have q36 := Cash.Proof.preL (Desk.ht k) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q13)
     have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
     have q38 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Desk.ht k)) (@Cash.Proof.normAtom ℝ q4 (q2⁻¹)) q37
     have q39 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (Desk.ht k) q2) q38
     have q40 := @Cash.Proof.normAtom ℝ q4 (Batch.h (Batch.On.batch z))
     let q41 := Cash.Proof.pre (Batch.h (Batch.On.batch z)) 1 Cash.Proof.eps
     have q42 := @Cash.Proof.cLeaf ℝ q4 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q43 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Desk.ht k) 1 q13)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q41)
     have q44 := Cash.Proof.normSub _ _ _ _ _ q39 (Cash.Proof.normNeg _ _ _ q40 q42) q43
     have q45 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q44 (@Batch.Out.h _ _ qi2 _ _ _ _ _ _ _ _ _ _ _ hz)
     have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (Desk.ht k) _ _ _ 1 q14) (@Eq.refl Bool true)
     have q47 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q41)
     have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q47 rfl
     let q49 := Cash.Proof.pre q2 1 q41
     have q50 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q33) (Cash.Proof.leaf ⟨0, 1, 0⟩ q49)
     have q51 := Cash.Proof.hmul _ _ _ _ _ q24 q45 (Cash.Proof.mulR _ _ _ _ _ _ q46 q48 q50)
     have q52 := @Cash.Proof.normAtom ℝ q4 (Desk.H k fun a => x.signal a.1)
     have q53 := @Cash.Proof.normAtom ℝ q4 (Batch.e (Batch.On.batch z))
     let q54 := Cash.Proof.pre (Batch.e (Batch.On.batch z)) 1 Cash.Proof.eps
     have q55 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q54)
     have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q55 rfl
     have q57 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q53 q56
     let q58 := Cash.Proof.pre q2 1 q54
     have q59 := @Cash.Proof.cLeaf ℝ q4 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q60 := Cash.Proof.normSub _ _ _ _ _ q52 (Cash.Proof.normNeg _ _ _ q57 q59) (@Cash.Proof.ajs ℝ _ _ _)
     have q61 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q60 this
     have q62 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q58) (@Eq.refl Bool true)
     let q63 := Cash.Proof.pre (Desk.H k fun a => x.signal a.1) 1 Cash.Proof.eps
     have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q63) (@Eq.refl Bool true)
     have q65 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q58) (Cash.Proof.leaf ⟨0, 1, 0⟩ q63)
     have q66 := Cash.Proof.heqMul _ _ _ q61 (Cash.Proof.mulL _ _ _ _ _ _ q62 q64 q65)
     have q67 := Cash.Proof.preR s _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q58)
     have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 rfl
     have q69 := Cash.Proof.preR s _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q63)
     have q70 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q69 rfl
     let q71 := Cash.Proof.pre s 1 q58
     let q72 := Cash.Proof.pre s 1 q63
     have q73 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q71) (Cash.Proof.leaf ⟨0, 1, 0⟩ q72)
     have q74 := Cash.Proof.heqMul _ _ _ q66 (Cash.Proof.mulL _ _ _ _ _ _ q68 q70 q73)
     have q75 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q76 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s 1 Cash.Proof.eps))
     have q77 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 s) q75 q76
     have q78 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q77 (@Ready.pos _ _ qi4 _ _ _ _ _ _ _ r)
     have q79 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Desk.e k) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q80 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Desk.e k)) q79
     have q81 := Cash.Proof.normSub _ _ _ _ _ q52 q80 (@Cash.Proof.ajs ℝ _ _ _)
     have q82 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q81 he
     have q83 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Desk.e k) 1 Cash.Proof.eps)
     have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL s _ _ _ 1 q83) rfl
     have q85 := @Cash.Proof.preL ℝ _ s Cash.Proof.eps q63 q63 1 (@Cash.Proof.epsL ℝ q4 q63)
     have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 (@Eq.refl Bool true)
     let q87 := Cash.Proof.pre s 1 (Cash.Proof.pre (Desk.e k) 1 Cash.Proof.eps)
     let q88 := Cash.Proof.leaf ⟨0, 1, 0⟩ q87
     have q89 := @Cash.Proof.aj ℝ q4 q88 (Cash.Proof.leaf ⟨1, 0, 0⟩ q72)
     have q90 := Cash.Proof.hmul _ _ _ _ _ q78 q82 (Cash.Proof.mulR _ _ _ _ _ _ q84 q86 q89)
     have q91 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre s 1 q54) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q92 := Cash.Proof.preL s _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q54)
     have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q92 rfl
     have q94 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 s) q53 q93
     have q95 := Cash.Proof.normSub _ _ _ _ _ q40 (Cash.Proof.normNeg _ _ _ q94 q91) (@Cash.Proof.ajs ℝ _ _ _)
     have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR s _ _ _ 1 q55) rfl
     have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
     let q98 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
     have q99 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q71) q98
     have q100 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q95 (Cash.Proof.mulR _ _ _ _ _ _ q96 q97 q99)
     have q101 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q29) q88
     have q102 := @Cash.Proof.cLeaf ℝ q4 q87 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL s _ _ _ 1 q83) rfl
     have q104 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 s) (@Cash.Proof.normAtom ℝ q4 (Desk.e k)) q103
     have q105 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Desk.ht k)) (Cash.Proof.normNeg _ _ _ q104 q102) q101
     have q106 := @Cash.Proof.cLeaf ℝ q4 q87 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q107 := @Cash.Proof.cLeaf ℝ q4 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q108 := Cash.Proof.both _ _ _ _ _ _ _ q106 q107 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q109 := Cash.Proof.normSub _ _ _ _ _ q100 (Cash.Proof.normNeg _ _ _ q105 q108) (@Cash.Proof.both ℝ _ q98 _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ q98 _) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     let q112 := Cash.Proof.leaf ⟨0, 1, 0⟩ q29
     have q113 := @Cash.Proof.cLeaf ℝ q4 q72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q114 := @Cash.Proof.cLeaf ℝ q4 q71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q115 := @Cash.Proof.right1 ℝ _ q112 (Cash.Proof.leaf ⟨0, 1, 0⟩ q71) (Cash.Proof.leaf ⟨1, 0, 0⟩ q71) Cash.Proof.z q112 q114 (@Cash.Proof.azr ℝ q4 q112)
     have q116 := Cash.Proof.both _ _ _ _ _ _ _ q113 q115 (@Cash.Proof.azl ℝ q4 q112)
     have q117 := Cash.Proof.right1 _ _ _ _ _ q116 (@Cash.Proof.aj ℝ q4 q98 q112)
     have q121 := fun (q1 : ¬q2 * point s (Batch.On.batch z) ≤ pot s k) => have q110 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q109 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q111 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q90 q110
       (@Cash.Proof.both ℝ _ q88 _ _ _ q98 _ _ (@Cash.Proof.right0 ℝ _ _ q98 q88 _ q98 q106 (@Cash.Proof.azl ℝ _ q98)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ q98 _)) :);
       have q118 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q74 q111 q117 :); have q119 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q51 q118 (@Cash.Proof.both ℝ _ _ _ q98 q112 _ _ _ (@Cash.Proof.cLeaf ℝ _ q49 _ _
       (@Eq.refl Bool true)) (@Cash.Proof.aj ℝ _ _ q112) (@Cash.Proof.azl ℝ _ _)) :); have q120 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q35 q119 (@Cash.Proof.both ℝ _ _ _ _ q112 _ _ _ (@Cash.Proof.cLeaf ℝ _ q33 _ _
       (@Eq.refl Bool true)) q107 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q120 :)
     exact Classical.byContradiction q121)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 qi5 qi6 _ _ qi7 qi8 _
   let q2 := point s (Batch.On.batch z)
   let q3 := point s (Batch.On.batch x)
   let q4 := point s (Batch.On.batch y)
   let q5 := q3 + q4 + s * paid K w j
   let q6 := ∑ i ∈ t, Nat.cast (m i) * Nat.cast (m j) * saving ι c (b i) (b j) (σ i) (σ j)
   let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q8 := @to_charZero _ _ qi4
   let q9 : ℝ := Nat.cast (finrank ℚ K)
   let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)
   have q11 := @Cash.Proof.ajs ℝ q7 q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre j 1 Cash.Proof.eps))
   have q12 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 w) (@Cash.Proof.normAtom ℝ q7 j) q11
   let q13 := Cash.Proof.pre (rexp (-j)) 1 Cash.Proof.eps
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q13) rfl
   have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 2) (@Cash.Proof.normAtom ℝ q7 (rexp (-j))) q14
   have q16 := @Cash.Proof.ajs ℝ q7 q10 (Cash.Proof.leaf ⟨2, 0, 0⟩ q13)
   have q17 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre j 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q13) q10)
   have q18 := Cash.Proof.normAdd _ _ _ _ _ q12 q15 (Cash.Proof.left1 _ _ _ _ _ q16 q17)
   let q19 := rdLog K
   have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q22 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q7 2) q21
   let q23 := Cash.Proof.pre q19 1 Cash.Proof.eps
   have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q23) rfl
   have q25 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q19) q22 q24
   have q26 := @Cash.Proof.cLeaf ℝ q7 q23 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q27 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 q19 2) q25) q26
   have q28 := Cash.Proof.normSub _ _ _ _ _ q18 q27 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q29 := Cash.Proof.preL q9 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q13)
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q29 rfl
   have q31 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre w 1 Cash.Proof.eps)
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q9 _ _ _ 1 q31) rfl
   let q33 := Cash.Proof.pre q9 1 q13
   let q34 := Cash.Proof.leaf ⟨2, 0, 0⟩ q33
   let q35 := Cash.Proof.pre q9 1 (Cash.Proof.pre w 1 Cash.Proof.eps)
   let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ q35
   have q37 := Cash.Proof.mulR _ _ _ _ _ _ q30 q32 (@Cash.Proof.aj ℝ q7 q34 q36)
   have q38 := Cash.Proof.preL q9 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q23)
   have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q38 rfl
   let q40 := Cash.Proof.pre q9 1 q23
   let q41 := Cash.Proof.leaf ⟨0, 1, 1⟩ q40
   let q42 := Cash.Proof.node q34 q36
   have q43 := Cash.Proof.mulR _ _ _ _ _ _ q39 q37 (@Cash.Proof.aj ℝ q7 q41 q42)
   have q44 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre j 1 Cash.Proof.eps)
   have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q9 _ _ _ 1 q44) rfl
   let q46 := Cash.Proof.pre q9 1 (Cash.Proof.pre j 1 Cash.Proof.eps)
   have q47 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q46) (Cash.Proof.node q41 q42)
   have q48 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q9) q28 (Cash.Proof.mulR _ _ _ _ _ _ q45 q43 q47)
   have q49 := @Cash.Proof.preL ℝ _ s Cash.Proof.eps q33 q33 1 (@Cash.Proof.epsL ℝ q7 q33)
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q49 (@Eq.refl Bool true)
   have q51 := @Cash.Proof.preL ℝ _ s Cash.Proof.eps q35 q35 1 (@Cash.Proof.epsL ℝ q7 q35)
   have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 (@Eq.refl Bool true)
   let q53 := Cash.Proof.pre s 1 q33
   let q54 := Cash.Proof.leaf ⟨2, 0, 0⟩ q53
   let q55 := Cash.Proof.pre s 1 q35
   let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
   have q57 := Cash.Proof.mulR _ _ _ _ _ _ q50 q52 (@Cash.Proof.ajs ℝ q7 q54 q56)
   have q58 := @Cash.Proof.preL ℝ _ s Cash.Proof.eps q40 q40 1 (@Cash.Proof.epsL ℝ q7 q40)
   have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q58 (@Eq.refl Bool true)
   let q60 := Cash.Proof.pre s 1 q40
   let q61 := Cash.Proof.leaf ⟨0, 1, 1⟩ q60
   let q62 := Cash.Proof.node q56 q54
   have q63 := Cash.Proof.mulR _ _ _ _ _ _ q59 q57 (@Cash.Proof.aj ℝ q7 q61 q62)
   have q64 := @Cash.Proof.preL ℝ _ s Cash.Proof.eps q46 q46 1 (@Cash.Proof.epsL ℝ q7 q46)
   have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 (@Eq.refl Bool true)
   let q66 := Cash.Proof.pre s 1 q46
   let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ q66
   have q68 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q61 q62) q67
   have q69 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 s) q48 (Cash.Proof.mulR _ _ _ _ _ _ q63 q65 q68)
   let q70 := Cash.Proof.pre q4 1 Cash.Proof.eps
   let q71 := Cash.Proof.leaf ⟨1, 0, 0⟩ q70
   let q72 := Cash.Proof.node q54 q71
   have q73 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q71 q54) (@Cash.Proof.aj ℝ q7 q56 q72)
   let q74 := Cash.Proof.node q56 q72
   have q75 := Cash.Proof.right1 _ _ _ _ _ q73 (@Cash.Proof.aj ℝ q7 q61 q74)
   let q76 := Cash.Proof.pre q3 1 Cash.Proof.eps
   let q77 := Cash.Proof.leaf ⟨1, 0, 0⟩ q76
   let q78 := Cash.Proof.node q61 q74
   have q79 := @Cash.Proof.aj ℝ q7 q78 (Cash.Proof.node q67 q77)
   have q80 := Cash.Proof.both _ _ _ _ _ _ _ q75 (@Cash.Proof.ajs ℝ q7 q77 q67) q79
   have q81 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ q3 q4 _ _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.ajs ℝ _ _ _)) q69 q80
   let q82 := Cash.Proof.pre q6 1 Cash.Proof.eps
   have q83 := @Cash.Proof.cLeaf ℝ q7 q82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q84 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q6) q83
   let q85 := Cash.Proof.leaf ⟨0, 1, 0⟩ q82
   let q86 := Cash.Proof.node q67 q85
   have q87 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q67 q85) (@Cash.Proof.aj ℝ q7 q86 q77)
   have q88 := @Cash.Proof.aj ℝ q7 q78 (Cash.Proof.node q86 q77)
   have q89 := Cash.Proof.normSub q5 _ _ _ _ q81 q84 (Cash.Proof.left1 _ _ _ _ _ q87 q88)
   have q90 := @Cash.Proof.cLeaf ℝ q7 q60 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q91 := @Cash.Proof.cLeaf ℝ q7 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q92 := @Cash.Proof.cLeaf ℝ q7 q53 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q93 := @Cash.Proof.cLeaf ℝ q7 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q94 := @Cash.Proof.both ℝ _ q54 q71 (Cash.Proof.leaf ⟨0, 2, 0⟩ q53) (Cash.Proof.leaf ⟨0, 1, 0⟩ q70) Cash.Proof.z Cash.Proof.z Cash.Proof.z q92 q93 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q95 := Cash.Proof.both _ _ _ _ _ _ _ q91 q94 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q96 := Cash.Proof.both _ _ _ _ _ _ _ q90 q95 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q97 := @Cash.Proof.cLeaf ℝ q7 q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q98 := @Cash.Proof.cLeaf ℝ q7 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q99 := @Cash.Proof.cLeaf ℝ q7 q82 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q100 := @Cash.Proof.both ℝ _ q67 q85 (Cash.Proof.leaf ⟨0, 1, 0⟩ q66) (Cash.Proof.leaf ⟨1, 0, 0⟩ q82) Cash.Proof.z Cash.Proof.z Cash.Proof.z q98 q99 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q101 := Cash.Proof.both _ _ _ _ _ _ _ q100 q97 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q102 := Cash.Proof.both _ _ _ _ _ _ _ q96 q101 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   let q103 := Cash.Proof.pre q2 1 Cash.Proof.eps
   let q104 := Cash.Proof.leaf ⟨1, 0, 0⟩ q103
   let q105 := Cash.Proof.leaf ⟨0, 1, 0⟩ q55
   let q106 := Cash.Proof.node q104 q105
   let q107 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ q53) (Cash.Proof.leaf ⟨0, 1, 0⟩ q70)
   have q108 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q104 q105) (@Cash.Proof.aj ℝ q7 q106 q107)
   let q109 := Cash.Proof.leaf ⟨1, 0, 1⟩ q60
   let q110 := Cash.Proof.node q106 q107
   have q111 := Cash.Proof.right1 _ _ _ _ _ q108 (@Cash.Proof.aj ℝ q7 q109 q110)
   have q112 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q109 q110) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q66) (Cash.Proof.leaf ⟨1, 0, 0⟩ q82)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q76))
   have q113 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) (Cash.Proof.normNeg _ _ _ q89 q102) (Cash.Proof.right0 _ _ _ _ _ q111 q112)
   have q115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q60) (@Eq.refl Bool true)
   have q116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q103) rfl
   have q117 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q55) (@Eq.refl Bool true)
   let q118 := Cash.Proof.leaf ⟨2, 0, 0⟩ q103
   let q119 := Cash.Proof.leaf ⟨0, 2, 0⟩ q55
   have q120 := Cash.Proof.mulL _ _ _ _ _ _ q116 q117 (@Cash.Proof.aj ℝ q7 q118 q119)
   have q121 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q7 q53) (@Eq.refl Bool true)
   have q122 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q70) rfl
   let q123 := Cash.Proof.leaf ⟨0, 4, 0⟩ q53
   let q124 := Cash.Proof.leaf ⟨0, 2, 0⟩ q70
   have q125 := Cash.Proof.mulL _ _ _ _ _ _ q121 q122 (@Cash.Proof.aj ℝ q7 q123 q124)
   let q126 := Cash.Proof.node q118 q119
   let q127 := Cash.Proof.node q123 q124
   have q128 := Cash.Proof.mulL _ _ _ _ _ _ q120 q125 (@Cash.Proof.aj ℝ q7 q126 q127)
   have q129 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q60) (Cash.Proof.node q126 q127)
   have q130 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q76) rfl
   have q131 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q66) (@Eq.refl Bool true)
   have q132 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q82) (@Eq.refl Bool true)
   let q133 := Cash.Proof.leaf ⟨0, 2, 0⟩ q66
   let q134 := Cash.Proof.leaf ⟨2, 0, 0⟩ q82
   have q135 := Cash.Proof.mulL _ _ _ _ _ _ q131 q132 (@Cash.Proof.aj ℝ q7 q133 q134)
   have q136 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q133 q134) (Cash.Proof.leaf ⟨0, 2, 0⟩ q76)
   have q137 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q115 q128 q129) (Cash.Proof.mulL _ _ _ _ _ _ q135 q130 q136) (@Cash.Proof.aj ℝ _ _ _)
   have q139 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q7 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) n
   let q140 : ℝ := Cash.Proof.pre (Nat.cast (Fintype.card I)) 1 Cash.Proof.eps
   have q141 := Cash.Proof.preL q19 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q140)
   have q142 := Cash.Proof.preL s _ _ _ 1 (Cash.Proof.preL q9 _ _ _ 1 q141)
   have q143 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q142 rfl
   have q144 := Cash.Proof.preL w _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q140)
   have q145 := Cash.Proof.preL s _ _ _ 1 (Cash.Proof.preL q9 _ _ _ 1 q144)
   have q146 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q145 (@Eq.refl Bool true)
   have q147 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q140)
   have q148 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q147 rfl
   let q149 := Cash.Proof.pre q2 1 q140
   let q150 := Cash.Proof.pre s 1 (Cash.Proof.pre q9 1 (Cash.Proof.pre w 1 q140))
   have q151 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨2, 0, 0⟩ q149) (Cash.Proof.leaf ⟨0, 2, 0⟩ q150)
   have q152 := Cash.Proof.preL (rexp (-j)) _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q140)
   have q153 := Cash.Proof.preL s _ _ _ 1 (Cash.Proof.preL q9 _ _ _ 1 q152)
   have q154 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) q153 (@Eq.refl Bool true)
   have q155 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q140)
   have q156 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q155 rfl
   let q157 := Cash.Proof.pre s 1 (Cash.Proof.pre q9 1 (Cash.Proof.pre (rexp (-j)) 1 q140))
   let q158 := Cash.Proof.pre q4 1 q140
   have q159 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨0, 4, 0⟩ q157) (Cash.Proof.leaf ⟨0, 2, 0⟩ q158)
   have q160 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q148 q146 q151) (Cash.Proof.mulL _ _ _ _ _ _ q154 q156 q159) (@Cash.Proof.aj ℝ _ _ _)
   have q161 := Cash.Proof.mulL _ _ _ _ _ _ q143 q160 (@Cash.Proof.aj ℝ _ _ _)
   have q162 := Cash.Proof.preL j _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q140)
   have q163 := Cash.Proof.preL s _ _ _ 1 (Cash.Proof.preL q9 _ _ _ 1 q162)
   have q164 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q163 (@Eq.refl Bool true)
   have q165 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q140)
   have q166 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q165 (@Eq.refl Bool true)
   let q167 := Cash.Proof.pre s 1 (Cash.Proof.pre q9 1 (Cash.Proof.pre j 1 q140))
   let q168 := Cash.Proof.leaf ⟨0, 2, 0⟩ q167
   let q169 := Cash.Proof.pre q6 1 q140
   let q170 := Cash.Proof.leaf ⟨2, 0, 0⟩ q169
   have q171 := Cash.Proof.mulL _ _ _ _ _ _ q164 q166 (@Cash.Proof.aj ℝ q7 q168 q170)
   have q172 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q140)
   have q173 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q172 rfl
   let q174 := Cash.Proof.pre q3 1 q140
   have q175 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.node q168 q170) (Cash.Proof.leaf ⟨0, 2, 0⟩ q174)
   have q176 := Cash.Proof.mulL _ _ _ _ _ _ q161 (Cash.Proof.mulL _ _ _ _ _ _ q171 q173 q175) (@Cash.Proof.ajs ℝ _ _ _)
   have q178 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (pot s x.desk)) (@Cash.Proof.normAtom ℝ q7 (pot s y.desk)) (@Cash.Proof.ajs ℝ _ _ _)
   have q179 := @Laws.toGrading _ _ qi2 _ _ qi6
   have q180 := @Cash.Proof.normAtom ℝ q7 (pot s (Desk.pair x.desk y.desk))
   let q181 := Cash.Proof.pre (pot s (Desk.pair x.desk y.desk)) 1 Cash.Proof.eps
   have q182 := @Cash.Proof.cLeaf ℝ q7 q181 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q183 := Cash.Proof.pre (pot s y.desk) 1 Cash.Proof.eps
   let q184 := Cash.Proof.leaf ⟨0, 1, 0⟩ q181
   have q185 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q183) q184
   let q186 := Cash.Proof.pre (pot s x.desk) 1 Cash.Proof.eps
   have q187 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q184 (Cash.Proof.leaf ⟨1, 0, 0⟩ q183)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q186)
   have q188 := Cash.Proof.normSub _ _ _ _ _ q178 (Cash.Proof.normNeg _ _ _ q180 q182) (Cash.Proof.left0 _ _ _ _ _ q185 q187)
   have q189 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q188 hd
   have q190 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q186) rfl
   have q191 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q181) (@Eq.refl Bool true)
   have q192 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q183) rfl
   let q193 := Cash.Proof.leaf ⟨0, 2, 0⟩ q181
   have q194 := @Cash.Proof.aj ℝ q7 q193 (Cash.Proof.leaf ⟨2, 0, 0⟩ q183)
   let q195 := Cash.Proof.leaf ⟨2, 0, 0⟩ q186
   have q196 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q193 (Cash.Proof.leaf ⟨2, 0, 0⟩ q183)) q195
   have q197 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q191 q192 q194) q190 q196
   have q198 := Cash.Proof.hmul _ _ _ _ _ q189 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q197
   have q199 := @Cash.Proof.normAtom ℝ q7 (Nat.cast (Fintype.card I))
   have q200 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q140)
   have q201 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q200 rfl
   have q202 := @Cash.Proof.normMul ℝ _ (Nat.cast (Fintype.card I)) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q140) q71 (Cash.Proof.leaf ⟨1, 0, 0⟩ q158) q199 (@Cash.Proof.normAtom ℝ q7 q4) q201
   have q203 := @Cash.Proof.cLeaf ℝ q7 q158 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q204 := @Cash.Proof.normNeg ℝ _ (Nat.cast (Fintype.card I) * q4) (Cash.Proof.leaf ⟨1, 0, 0⟩ q158) (Cash.Proof.leaf ⟨0, 1, 0⟩ q158) q202 q203
   have q205 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (pot s y.desk)) q204 (@Cash.Proof.aj ℝ _ _ _)
   have q206 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q205 (scale y)
   have q207 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q183) rfl
   have q208 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q158) (@Eq.refl Bool true)
   let q209 := Cash.Proof.leaf ⟨2, 0, 0⟩ q158
   have q210 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 2, 0⟩ q183) q209
   have q211 := Cash.Proof.heqMul _ _ _ q206 (Cash.Proof.mulL _ _ _ _ _ _ q207 q208 q210)
   have q212 := @Cash.Proof.cLeaf ℝ q7 q149 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q213 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q140)
   have q214 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q213 rfl
   have q215 := @Cash.Proof.normMul ℝ _ (Nat.cast (Fintype.card I)) q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q140) q104 (Cash.Proof.leaf ⟨1, 0, 0⟩ q149) q199 (@Cash.Proof.normAtom ℝ q7 q2) q214
   have q216 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (pot s k)) (Cash.Proof.normNeg _ _ _ q215 q212) (@Cash.Proof.aj ℝ _ _ _)
   have q217 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q216 hz'
   let q218 := Cash.Proof.pre (pot s k) 1 Cash.Proof.eps
   have q219 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q218) rfl
   have q220 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q149) (@Eq.refl Bool true)
   let q221 := Cash.Proof.leaf ⟨2, 0, 0⟩ q218
   let q222 := Cash.Proof.leaf ⟨0, 2, 0⟩ q149
   have q223 := Cash.Proof.mulL _ _ _ _ _ _ q219 q220 (@Cash.Proof.aj ℝ q7 q221 q222)
   have q224 := Cash.Proof.hmul _ _ _ _ _ q217 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q223
   have q225 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q211 q224 (@Cash.Proof.both ℝ _ _ q209 q221 q222 _ _ _ (@Cash.Proof.aj ℝ _ _ q221) (@Cash.Proof.ajs ℝ _ q209 q222) (@Cash.Proof.aj ℝ _ _ _))
   have q226 := @Cash.Proof.cLeaf ℝ q7 q183 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q227 := Cash.Proof.right0 _ _ _ _ _ q226 (@Cash.Proof.azl ℝ q7 q221)
   have q228 := Cash.Proof.left1 _ _ _ _ _ q227 (@Cash.Proof.aj ℝ q7 q193 q221)
   let q229 := Cash.Proof.node q209 q195
   have q230 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q195 q209) (@Cash.Proof.aj ℝ q7 q222 q229)
   have q231 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q193 q221) (Cash.Proof.node q222 q229)
   have q232 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q198 q225 (Cash.Proof.both _ _ _ _ _ _ _ q228 q230 q231)
   have q233 := Cash.Proof.preR q19 _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q140)
   have q234 := Cash.Proof.preR s _ _ _ 1 (Cash.Proof.preR q9 _ _ _ 1 q233)
   have q235 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q234 (@Eq.refl Bool true)
   have q236 := Cash.Proof.preR w _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q140)
   have q237 := Cash.Proof.preR s _ _ _ 1 (Cash.Proof.preR q9 _ _ _ 1 q236)
   have q238 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q237 (@Eq.refl Bool true)
   have q239 := Cash.Proof.preR (rexp (-j)) _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q140)
   have q240 := Cash.Proof.preR s _ _ _ 1 (Cash.Proof.preR q9 _ _ _ 1 q239)
   have q241 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q240 (@Eq.refl Bool true)
   have q242 := Cash.Proof.mulR _ _ _ _ _ _ q238 q241 (@Cash.Proof.aj ℝ _ _ _)
   have q243 := Cash.Proof.mulR _ _ _ _ _ _ q235 q242 (@Cash.Proof.aj ℝ _ _ _)
   have q244 := Cash.Proof.preR j _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q140)
   have q245 := Cash.Proof.preR s _ _ _ 1 (Cash.Proof.preR q9 _ _ _ 1 q244)
   have q246 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q245 (@Eq.refl Bool true)
   have q247 := Cash.Proof.preR q6 _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q140)
   have q248 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q247 (@Eq.refl Bool true)
   let q249 := Cash.Proof.leaf ⟨1, 0, 0⟩ q167
   let q250 := Cash.Proof.leaf ⟨0, 1, 0⟩ q169
   have q251 := Cash.Proof.mulR _ _ _ _ _ _ q246 q248 (@Cash.Proof.aj ℝ q7 q249 q250)
   have q252 := Cash.Proof.mulR _ _ _ _ _ _ q243 q251 (@Cash.Proof.ajs ℝ _ _ _)
   have q253 := Cash.Proof.normMul _ _ _ _ _ q199 (@Cash.Proof.normSub ℝ _ _ q6 _ q85 _ q69 q84 (@Cash.Proof.left1 ℝ _ _ q67 q85 q86 _ (@Cash.Proof.aj ℝ q7 q67 q85) (@Cash.Proof.aj ℝ _ _ q86))) q252
   have q254 := Cash.Proof.normAdd _ _ _ _ _ q180 q253 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q255 := @Cash.Proof.cLeaf ℝ q7 q218 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q256 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (pot s k)) q255
   have q257 := @Cash.Proof.ajs ℝ q7 q250 (Cash.Proof.leaf ⟨0, 1, 0⟩ q218)
   let q258 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q218) q250
   have q259 := Cash.Proof.left1 _ _ _ _ _ q257 (@Cash.Proof.aj ℝ q7 q249 q258)
   let q260 := Cash.Proof.leaf ⟨1, 0, 0⟩ q181
   let q261 := Cash.Proof.node q249 q258
   have q262 := Cash.Proof.left1 _ _ _ _ _ q259 (@Cash.Proof.aj ℝ q7 q260 q261)
   let q263 := Cash.Proof.pre s 1 (Cash.Proof.pre q9 1 (Cash.Proof.pre q19 1 q140))
   have q264 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q260 q261) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q263) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q150) (Cash.Proof.leaf ⟨2, 0, 0⟩ q157)))
   have q265 := Cash.Proof.normSub _ _ _ _ _ q254 q256 (Cash.Proof.left0 _ _ _ _ _ q262 q264)
   have q266 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q265 hpot
   have q267 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q181) rfl
   have q268 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q167) (@Eq.refl Bool true)
   have q269 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q218) rfl
   have q270 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q169) (@Eq.refl Bool true)
   let q271 := Cash.Proof.leaf ⟨0, 2, 0⟩ q169
   have q272 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 2, 0⟩ q218) q271
   let q273 := Cash.Proof.leaf ⟨2, 0, 0⟩ q167
   let q274 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ q218) q271
   have q275 := Cash.Proof.mulL _ _ _ _ _ _ q268 (Cash.Proof.mulL _ _ _ _ _ _ q269 q270 q272) (@Cash.Proof.aj ℝ q7 q273 q274)
   let q276 := Cash.Proof.leaf ⟨2, 0, 0⟩ q181
   let q277 := Cash.Proof.node q273 q274
   have q278 := Cash.Proof.mulL _ _ _ _ _ _ q267 q275 (@Cash.Proof.aj ℝ q7 q276 q277)
   have q279 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q263) (@Eq.refl Bool true)
   have q280 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q150) (@Eq.refl Bool true)
   have q281 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q157) (@Eq.refl Bool true)
   let q282 := Cash.Proof.leaf ⟨2, 0, 0⟩ q150
   let q283 := Cash.Proof.leaf ⟨4, 0, 0⟩ q157
   have q284 := Cash.Proof.mulL _ _ _ _ _ _ q280 q281 (@Cash.Proof.aj ℝ q7 q282 q283)
   let q285 := Cash.Proof.leaf ⟨0, 1, 0⟩ q263
   have q286 := @Cash.Proof.aj ℝ q7 q285 (Cash.Proof.node q282 q283)
   have q287 := Cash.Proof.mulL _ _ _ _ _ _ q278 (Cash.Proof.mulL _ _ _ _ _ _ q279 q284 q286) (@Cash.Proof.aj ℝ _ _ _)
   have q288 := Cash.Proof.hmul _ _ _ _ _ q266 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q287
   have q289 := @Cash.Proof.cLeaf ℝ q7 q174 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q290 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q140)
   have q291 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q290 rfl
   have q292 := @Cash.Proof.normMul ℝ _ (Nat.cast (Fintype.card I)) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q140) q77 (Cash.Proof.leaf ⟨1, 0, 0⟩ q174) q199 (@Cash.Proof.normAtom ℝ q7 q3) q291
   have q293 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (pot s x.desk)) (Cash.Proof.normNeg _ _ _ q292 q289) (@Cash.Proof.ajs ℝ _ _ _)
   have q294 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q293 (scale x)
   have q295 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q174) (@Eq.refl Bool true)
   have q296 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q186) rfl
   let q297 := Cash.Proof.leaf ⟨2, 0, 0⟩ q174
   let q298 := Cash.Proof.leaf ⟨0, 2, 0⟩ q186
   have q299 := Cash.Proof.mulL _ _ _ _ _ _ q295 q296 (@Cash.Proof.aj ℝ q7 q297 q298)
   let q300 := Cash.Proof.node q297 q276
   have q301 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q276 q297) (@Cash.Proof.aj ℝ q7 q300 q277)
   let q302 := Cash.Proof.node q283 q298
   have q303 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q283 q298) (@Cash.Proof.aj ℝ q7 q282 q302)
   let q304 := Cash.Proof.node q282 q302
   have q305 := Cash.Proof.left1 _ _ _ _ _ q303 (@Cash.Proof.aj ℝ q7 q285 q304)
   have q306 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q300 q277) (Cash.Proof.node q285 q304)
   have q307 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q288 (Cash.Proof.heqMul _ _ _ q294 q299) (Cash.Proof.both _ _ _ _ _ _ _ q301 q305 q306)
   have q308 := @Cash.Proof.cLeaf ℝ q7 q181 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q309 := @Cash.Proof.right1 ℝ _ q297 q276 q193 Cash.Proof.z q297 q308 (@Cash.Proof.azr ℝ q7 q297)
   have q310 := @Cash.Proof.cLeaf ℝ q7 q218 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q311 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q218) q271 q221 Cash.Proof.z q271 q310 (@Cash.Proof.azl ℝ q7 q271)
   have q312 := @Cash.Proof.right1 ℝ _ q273 q274 q221 q271 (Cash.Proof.node q273 q271) q311 (@Cash.Proof.aj ℝ q7 q273 q271)
   have q313 := @Cash.Proof.aj ℝ q7 q297 (Cash.Proof.node q273 q271)
   have q314 := @Cash.Proof.cLeaf ℝ q7 q186 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   let q315 := Cash.Proof.node q209 q283
   have q316 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q209 q283) q314 (@Cash.Proof.azr ℝ q7 q315)
   let q317 := Cash.Proof.node q222 q282
   have q318 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q222 q282) q316 (@Cash.Proof.aj ℝ q7 q317 q315)
   have q319 := @Cash.Proof.aj ℝ q7 q285 (Cash.Proof.node q317 q315)
   have q320 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q309 q312 q313) (Cash.Proof.right1 _ _ _ _ _ q318 q319) (@Cash.Proof.aj ℝ _ _ _)
   have q321 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q232 q307 q320
   have q322 := @Cash.Proof.cLeaf ℝ q7 q263 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q323 := @Cash.Proof.cLeaf ℝ q7 q149 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q324 := @Cash.Proof.cLeaf ℝ q7 q150 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q325 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨2, 0, 0⟩ q149) (Cash.Proof.leaf ⟨0, 2, 0⟩ q150) q222 q282 Cash.Proof.z Cash.Proof.z Cash.Proof.z q323 q324 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q326 := @Cash.Proof.cLeaf ℝ q7 q158 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q327 := @Cash.Proof.cLeaf ℝ q7 q157 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have q328 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q158) (Cash.Proof.leaf ⟨0, 4, 0⟩ q157) q209 q283 Cash.Proof.z Cash.Proof.z Cash.Proof.z q326 q327 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q329 := Cash.Proof.both _ _ _ _ _ _ _ q325 q328 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q330 := Cash.Proof.both _ _ _ _ _ _ _ q322 q329 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q331 := @Cash.Proof.cLeaf ℝ q7 q174 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q332 := @Cash.Proof.cLeaf ℝ q7 q167 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q333 := @Cash.Proof.cLeaf ℝ q7 q169 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q334 := @Cash.Proof.both ℝ _ q168 q170 q273 q271 Cash.Proof.z Cash.Proof.z Cash.Proof.z q332 q333 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q335 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q174) (Cash.Proof.node q168 q170) q297 (Cash.Proof.node q273 q271) Cash.Proof.z Cash.Proof.z Cash.Proof.z q331 q334 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q336 := Cash.Proof.both _ _ _ _ _ _ _ q335 q330 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q338 := fun (q1 : ¬q2 ≤ q5 - q6) => have q114 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q113 (@Cash.Proof.negLE ℝ _ q2 _ q1) :); have q138 := (Cash.Proof.hmul _ _ _ _ _ q114 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q137 :);
     have q177 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q138 q139 q176 :); have q337 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q177 q321 q336 :); (Cash.Proof.hfalse q337 :)
   exact Classical.byContradiction q338)

lemma merge (r : Ready K b m t j c s w)
    (x y : Batch P K) (cx : x.Cube w) (cy : y.Cube (w+j))
    (tx : ∀ i ∈ t, x.Tagged (paint ι (σ i)) (b i) (m i))
    (ty : y.Tagged (paint ι (σ j)) (b j) (m j)) :
    ∃ z : Batch P K,
      z.Cube w ∧
      (∀ i ∈ insert j t, z.Tagged (paint ι (σ i)) (b i) (m i)) ∧
      point s z ≤ point s x + point s y + s * paid K w j -
        ∑ i ∈ t, m i * (m j : ℝ) * saving ι c (b i) (b j) (σ i) (σ j) := by
  have hx := x.copy_spread (Equiv.refl (x.I × y.I))
  have hy := y.copy_spread (Equiv.prodComm x.I y.I)
  obtain ⟨z,c,t,h⟩ := merge_common ι σ r
    (x.spread (Equiv.refl (x.I × y.I))) (y.spread (Equiv.prodComm x.I y.I))
    (hx.cube cx) (hy.cube cy)
    (fun i hi => hx.tagged (tx i hi)) (hy.tagged ty)
  exact ⟨z,c,t,h.trans (by (set_option backward.isDefEq.respectTransparency false in
                            rename_i qi1 qi2 qi3 qi4 qi5 qi6 _ _ qi7 qi8
                            have q2 := @instNonemptyProd _ _ (@Batch.lanes_ne _ _ qi2 S P K qi3 x) (@Batch.lanes_ne _ _ qi2 S P K qi3 y)
                            have q3 := @Laws.toGrading _ _ qi2 _ _ qi6
                            let q4 := Batch.On.batch (Batch.spread x (Equiv.refl (x.I × y.I)))
                            let q5 := point s q4
                            let q6 := Batch.On.batch (Batch.spread y (Equiv.prodComm x.I y.I))
                            let q7 := q5 + point s q6 + s * paid K w j
                            let q8 := ∑ i ∈ qi7, Nat.cast (m i) * Nat.cast (m j) * saving ι qi8 (b i) (b j) (σ i) (σ j)
                            let q9 := point s x + point s y + s * paid K w j
                            let q10 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                            let q11 := Batch.e q4
                            let q12 := Cash.Proof.pre q11 1 Cash.Proof.eps
                            have q13 := @Cash.Proof.cLeaf ℝ q10 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 q11) q13
                            let q15 := Cash.Proof.pre (Batch.e x) 1 Cash.Proof.eps
                            have q16 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
                            have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 (Batch.e x)) q14 q16
                            have q18 := @Cash.Proof.certify _ q10 Cash.Proof.Kind.eq _ _ _ q17 (@Batch.Out.e _ _ qi2 _ _ _ _ _ _ _ _ _ _ _ hx)
                            have q19 := Cash.Proof.preR s _ _ _ 1 (@Cash.Proof.epsR ℝ q10 q15)
                            have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                            have q21 := @Cash.Proof.preR ℝ _ s q12 Cash.Proof.eps q12 1 (@Cash.Proof.epsR ℝ q10 q12)
                            have q22 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q21 (@Eq.refl Bool true)
                            let q23 := Cash.Proof.pre s 1 q15
                            let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
                            let q25 := Cash.Proof.pre s 1 q12
                            let q26 := Cash.Proof.leaf ⟨0, 1, 0⟩ q25
                            have q27 := Cash.Proof.mulL _ _ _ _ _ _ q20 q22 (@Cash.Proof.aj ℝ q10 q24 q26)
                            have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q10 q23) rfl
                            have q29 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q25) (@Eq.refl Bool true)
                            let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
                            have q31 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q23) q30
                            have q32 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q18 q27) (Cash.Proof.mulL _ _ _ _ _ _ q28 q29 q31)
                            let q33 := Batch.h q6
                            let q34 := Cash.Proof.pre q33 1 Cash.Proof.eps
                            have q35 := @Cash.Proof.cLeaf ℝ q10 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q36 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 q33) q35
                            let q37 := Cash.Proof.pre (Batch.h y) 1 Cash.Proof.eps
                            have q38 := @Cash.Proof.ajs ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q37) (Cash.Proof.leaf ⟨0, 1, 0⟩ q34)
                            have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 (Batch.h y)) q36 q38
                            have q40 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q39 (@Batch.Out.h _ _ qi2 _ _ _ _ _ _ _ _ _ _ _ hy)
                            have q41 := @Cash.Proof.preL ℝ _ s Cash.Proof.eps q12 q12 1 (@Cash.Proof.epsL ℝ q10 q12)
                            have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 (@Eq.refl Bool true)
                            have q43 := @Cash.Proof.normMul ℝ _ s q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) q30 (@Cash.Proof.normAtom ℝ q10 s) (@Cash.Proof.normAtom ℝ q10 q11) q42
                            have q44 := @Cash.Proof.cLeaf ℝ q10 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q45 := @Cash.Proof.normNeg ℝ _ (s * q11) q30 q26 q43 q44
                            let q46 := Batch.h q4
                            let q47 := Cash.Proof.pre q46 1 Cash.Proof.eps
                            let q48 := Cash.Proof.leaf ⟨1, 0, 0⟩ q47
                            have q49 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q46) q45 (@Cash.Proof.aj ℝ q10 q48 q26)
                            let q50 := Batch.e q6
                            let q51 := Cash.Proof.pre q50 1 Cash.Proof.eps
                            have q52 := Cash.Proof.preL s _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q51)
                            have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q52 (@Eq.refl Bool true)
                            have q54 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 s) (@Cash.Proof.normAtom ℝ q10 q50) q53
                            let q55 := Cash.Proof.pre s 1 q51
                            have q56 := @Cash.Proof.cLeaf ℝ q10 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q33) (Cash.Proof.normNeg _ _ _ q54 q56) (@Cash.Proof.aj ℝ _ _ _)
                            have q58 := Cash.Proof.normAdd _ _ _ _ _ q49 q57 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q48 q26 _ _ _ (@Cash.Proof.aj ℝ _ q26 _) (@Cash.Proof.aj ℝ _ q48 _)) (@Cash.Proof.aj ℝ _ _ _))
                            let q59 := Cash.Proof.pre (paid K w j) 1 Cash.Proof.eps
                            have q60 := Cash.Proof.preL s _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q59)
                            have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
                            have q62 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 s) (@Cash.Proof.normAtom ℝ q10 (paid K w j)) q61
                            have q63 := Cash.Proof.normAdd (q5 + (q33 - s * q50)) _ _ _ _ q58 q62 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                            let q64 := Cash.Proof.pre q8 1 Cash.Proof.eps
                            let q65 := Cash.Proof.leaf ⟨0, 1, 0⟩ q64
                            let q66 := Cash.Proof.node q26 q65
                            let q67 := Cash.Proof.leaf ⟨0, 1, 0⟩ q55
                            have q68 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q26 q65) (@Cash.Proof.aj ℝ q10 q66 q67)
                            let q69 := Cash.Proof.node q66 q67
                            have q70 := Cash.Proof.left1 _ _ _ _ _ q68 (@Cash.Proof.aj ℝ q10 q48 q69)
                            let q71 := Cash.Proof.leaf ⟨1, 0, 0⟩ q34
                            have q72 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s 1 q59)) q71) (Cash.Proof.node q48 q69)
                            have q73 := @Cash.Proof.cLeaf ℝ q10 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            let q74 := Cash.Proof.leaf ⟨1, 0, 0⟩ q64
                            have q75 := @Cash.Proof.normNeg ℝ _ q8 q74 q65 (@Cash.Proof.normAtom ℝ q10 q8) q73
                            have q76 := Cash.Proof.normSub q7 _ _ _ _ q63 q75 (Cash.Proof.left1 _ _ _ _ _ q70 q72)
                            have q77 := Cash.Proof.preL s _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q15)
                            have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q77 rfl
                            have q79 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 s) (@Cash.Proof.normAtom ℝ q10 (Batch.e x)) q78
                            have q80 := @Cash.Proof.cLeaf ℝ q10 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q81 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 (Batch.h x)) (Cash.Proof.normNeg _ _ _ q79 q80) (@Cash.Proof.ajs ℝ _ _ _)
                            let q82 := Cash.Proof.pre (Batch.e y) 1 Cash.Proof.eps
                            have q83 := Cash.Proof.preL s _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q82)
                            have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q83 rfl
                            have q85 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 s) (@Cash.Proof.normAtom ℝ q10 (Batch.e y)) q84
                            let q86 := Cash.Proof.pre s 1 q82
                            have q87 := @Cash.Proof.cLeaf ℝ q10 q86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q88 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 (Batch.h y)) (Cash.Proof.normNeg _ _ _ q85 q87) (@Cash.Proof.ajs ℝ _ _ _)
                            have q89 := Cash.Proof.normAdd _ _ _ _ _ q81 q88 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                            have q90 := Cash.Proof.normAdd (point s x + (Batch.h y - s * Batch.e y)) _ _ _ _ q89 q62 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                            have q91 := Cash.Proof.normSub q9 _ _ _ _ q90 q75 (@Cash.Proof.left1 ℝ _ _ _ q65 _ _ (@Cash.Proof.left1 ℝ _ _ _ q65 _ _ (@Cash.Proof.ajs ℝ _ _ q65) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                            have q92 := @Cash.Proof.cLeaf ℝ q10 q86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q93 := @Cash.Proof.cLeaf ℝ q10 q64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            let q94 := Cash.Proof.pre (Batch.h x) 1 Cash.Proof.eps
                            have q95 := @Cash.Proof.cLeaf ℝ q10 q94 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q96 := @Cash.Proof.cLeaf ℝ q10 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q97 := Cash.Proof.both _ _ _ _ _ _ _ q95 q96 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
                            let q98 := Cash.Proof.leaf ⟨1, 0, 0⟩ q94
                            let q99 := Cash.Proof.leaf ⟨0, 1, 0⟩ q37
                            let q100 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q94) q99
                            have q101 := @Cash.Proof.both ℝ _ q65 (Cash.Proof.node q98 (Cash.Proof.leaf ⟨1, 0, 0⟩ q37)) q74 q100 Cash.Proof.z Cash.Proof.z Cash.Proof.z q93 q97 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
                            have q102 := Cash.Proof.both _ _ _ _ _ _ _ q92 q101 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
                            have q103 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre s 1 q59) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q104 := @Cash.Proof.cLeaf ℝ q10 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q105 := Cash.Proof.both _ _ _ _ _ _ _ q103 q104 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
                            have q106 := Cash.Proof.both _ _ _ _ _ _ _ q105 q102 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
                            let q107 := Cash.Proof.leaf ⟨1, 0, 0⟩ q86
                            have q108 := @Cash.Proof.left1 ℝ _ q26 q65 q74 Cash.Proof.z q26 q93 (@Cash.Proof.azr ℝ q10 q26)
                            let q109 := Cash.Proof.node q100 q67
                            have q110 := Cash.Proof.both _ _ _ _ _ _ _ q108 (@Cash.Proof.ajs ℝ q10 q67 q100) (@Cash.Proof.aj ℝ q10 q26 q109)
                            let q111 := Cash.Proof.node q48 q107
                            let q112 := Cash.Proof.node q26 q109
                            have q113 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q48 q107) q110 (@Cash.Proof.aj ℝ q10 q111 q112)
                            let q114 := Cash.Proof.node q71 q24
                            have q115 := Cash.Proof.both _ _ _ _ _ _ _ q103 (@Cash.Proof.aj ℝ q10 q71 q24) (@Cash.Proof.azl ℝ q10 q114)
                            have q116 := @Cash.Proof.aj ℝ q10 q114 (Cash.Proof.node q111 q112)
                            have q117 := Cash.Proof.normSub _ _ _ _ _ q76 (Cash.Proof.normNeg _ _ _ q91 q106) (Cash.Proof.both _ _ _ _ _ _ _ q115 q113 q116)
                            have q119 := @Cash.Proof.cLeaf ℝ q10 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            let q120 := Cash.Proof.leaf ⟨1, 0, 0⟩ q51
                            let q121 := Cash.Proof.leaf ⟨0, 1, 0⟩ q51
                            have q122 := @Cash.Proof.normNeg ℝ _ q50 q120 q121 (@Cash.Proof.normAtom ℝ q10 q50) q119
                            have q123 := @Cash.Proof.ajs ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q82) q121
                            have q124 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 (Batch.e y)) q122 q123
                            have q125 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q124 (@Batch.Out.e _ _ qi2 _ _ _ _ _ _ _ _ _ _ _ hy)
                            have q126 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q51) (@Eq.refl Bool true)
                            have q127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q10 q82) rfl
                            have q128 := @Cash.Proof.aj ℝ q10 q120 (Cash.Proof.leaf ⟨0, 1, 0⟩ q82)
                            have q129 := @Cash.Proof.mulL ℝ _ q121 (Cash.Proof.leaf ⟨1, 0, 0⟩ q82) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q120 (Cash.Proof.leaf ⟨0, 1, 0⟩ q82) (Cash.Proof.node q120 (Cash.Proof.leaf
                              ⟨0, 1, 0⟩ q82)) q126 q127 q128
                            have q130 := Cash.Proof.preR s _ _ _ 1 (@Cash.Proof.epsR ℝ q10 q51)
                            have q131 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q130 rfl
                            have q132 := Cash.Proof.preR s _ _ _ 1 (@Cash.Proof.epsR ℝ q10 q82)
                            have q133 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q132 rfl
                            let q134 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
                            have q135 := @Cash.Proof.ajs ℝ q10 q134 (Cash.Proof.leaf ⟨0, 1, 0⟩ q86)
                            have q136 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q125 q129) (Cash.Proof.mulL _ _ _ _ _ _ q131 q133 q135)
                            have q137 := @Cash.Proof.cLeaf ℝ q10 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            let q138 := Cash.Proof.leaf ⟨0, 1, 0⟩ q47
                            have q139 := @Cash.Proof.normNeg ℝ _ q46 q48 q138 (@Cash.Proof.normAtom ℝ q10 q46) q137
                            have q140 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 (Batch.h x)) q139 (@Cash.Proof.ajs ℝ q10 q98 q138)
                            have q141 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q140 (@Batch.Out.h _ _ qi2 _ _ _ _ _ _ _ _ _ _ _ hx)
                            have q142 := Cash.Proof.hadd _ _ _ _ _ q136 q141 (@Cash.Proof.both ℝ _ _ q134 q138 q98 _ _ _ (@Cash.Proof.ajs ℝ _ _ q138) (@Cash.Proof.ajs ℝ _ q134 q98) (@Cash.Proof.aj ℝ _ _ _))
                            have q143 := @Cash.Proof.cLeaf ℝ q10 q94 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q144 := Cash.Proof.left0 _ _ _ _ _ q143 (@Cash.Proof.azl ℝ q10 q99)
                            have q145 := @Cash.Proof.cLeaf ℝ q10 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q146 := @Cash.Proof.both ℝ _ q100 q67 q98 q134 q99 Cash.Proof.z q99 q144 q145 (@Cash.Proof.azr ℝ q10 q99)
                            have q147 := @Cash.Proof.left1 ℝ _ q26 q109 (Cash.Proof.node q98 q134) q99 (Cash.Proof.node q26 q99) q146 (@Cash.Proof.aj ℝ q10 q26 q99)
                            have q148 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q48 q107 q138 _ _ _ _ q137 q87 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)) q147 (@Cash.Proof.azl ℝ _ _)
                            have q149 := @Cash.Proof.aj ℝ q10 q114 (Cash.Proof.node q26 q99)
                            have q153 := fun (q1 : ¬q7 - q8 ≤ q9 - q8) => have q118 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q117 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q150 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q118 q142
                              (Cash.Proof.left1 _ _ _ _ _ q148 q149) :); have q151 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q40 q150 (@Cash.Proof.both ℝ _ _ _ q114 _ q24 q26 _ (@Cash.Proof.right0 ℝ _ q71 q24 _ _ q24
                              (@Cash.Proof.cLeaf ℝ _ q34 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q24)) (@Cash.Proof.right1 ℝ _ q26 q99 _ _ q26 q96 (@Cash.Proof.azr ℝ q10 q26)) (@Cash.Proof.aj ℝ q10 q24 q26)) :);
                              have q152 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q32 q151 (@Cash.Proof.both ℝ _ _ q30 q24 q26 _ _ _ q104 q44 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)) :); (Cash.Proof.hfalse q152 :)
                            exact Classical.byContradiction q153))⟩

end OAI.NumberTheory.RankCircuits.DES
