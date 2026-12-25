-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.PF.Stock

/-!
# Positive real rates

A sequence of goods realizes a rate stock if expressible as products of
powers, each with the assigned exponent growth (limits along a common
ultrafilter). Two realizations of the same stock coincide after multiplying
each by a zero-rate stock.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Filter Topology

variable {V S : Type} {P : Market V S} {E F : Type*} [CommMonoid E] [CommMonoid F]

/-- A monoid product at given rates. -/
inductive Rate (P : Market V S) : (ℕ → E) → Stock E → Prop
| one : Rate P (fun _ => 1) 0
| pow {k : ℕ → ℕ} {r : ℝ} (h : Tendsto (fun n => P.ρ n * k n) P.ultra (𝓝 r))
    (e : E) : Rate P (fun n => e ^ k n) (r • lot e)
| mul {a b x y} (ha : Rate P a x) (hb : Rate P b y) :
    Rate P (fun n => a n * b n) (x + y)

namespace Rate

variable {a b : ℕ → E} {x y : Stock E}

lemma prod {ι : Type*} {a : ι → ℕ → E} {x : ι → Stock E} {s : Finset ι}
    (h : ∀ i ∈ s, Rate P (a i) (x i)) :
    Rate P (fun n => ∏ i ∈ s, a i n) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,Finset.sum_empty]; exact one
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi,Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))


lemma map (h : Rate P a x) (f : E →* F) :
    Rate P (fun n => f (a n)) (ship f x) := by
  induction h with
  | one => simp only [map_one, map_zero]; exact one
  | pow h e =>
    simp only [map_pow, map_smul, ship_lot]
    exact pow h _
  | mul _ _ ia ib => simpa only [map_mul,map_add] using ia.mul ib

lemma cost (h : Rate P a x) (p : E → ℝ)
    (hp : ∀ a b, p (a*b) = p a + p b) :
    Tendsto (fun n => P.ρ n * p (a n)) P.ultra (𝓝 (bill p x)) := by
  have h0 := hp 1 1
  rw [mul_one] at h0
  have h1 : p 1 = 0 := by (set_option backward.isDefEq.respectTransparency false in
                           rename_i qi1
                           let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                           let q3 := Cash.Proof.pre (p 1) 1 Cash.Proof.eps
                           have q4 := @Cash.Proof.aLeaf ℝ q2 q3 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) (@Cash.Proof.normNeg ℝ _ _ _ _
                             (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) q4
                           have q6 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.eq _ _ _ q5 h0
                           have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q3) rfl
                           have q9 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (p 1)) q9
                           have q11 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                           have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q10 q11
                           have q13 := fun (q8 : Cash.Proof.cmp Cash.Proof.Kind.gt (p 1) 0) => Cash.Proof.certify _ _ _ _ q12 q8
                           have q16 := fun (q14 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 (p 1)) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (p 1)) (@Cash.Proof.normNeg ℝ _ _ _ _
                             (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q14
                           have q18 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q3) rfl
                           have q20 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q6 q7) q19
                           have q22 := fun (q17 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q17 q20 q18)
                           have q25 := fun (q1 : ¬p 1 = 0) => have q23 := (Or.resolve_left (Or.imp q13 q16 (Cash.Proof.neCases _ _ _ q1)) q22 :); have q24 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q6 q7) q23 q18 :);
                             (Cash.Proof.hfalse q24 :)
                           exact Classical.byContradiction q25)
  have hk a (k : ℕ) : p (a^k) = k * p a := by
    induction k with
    | zero => simp [h1]
    | succ k ih => rw [pow_succ,hp]; (set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1 _
                                      let q2 := p (a ^ k) + p a
                                      let q3 := Nat.cast (k + 1) * p a
                                      let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                      have q5 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)
                                      have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (p a) _ _ _ 1 q5) rfl
                                      have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast k)) (@Cash.Proof.normAtom ℝ q4 (p a)) q6
                                      have q8 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (p (a ^ k)) 1 Cash.Proof.eps :) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (p (a ^ k) :)) q8
                                      have q10 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (p a) 1 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (p
                                        (a ^ k)) 1 Cash.Proof.eps) :)
                                      have q11 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q7 q9 q10) ih
                                      have q13 := Eq.trans (@Cash.Rules.castNatAdd ℝ q4 k 1) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast k)) (@Cash.Proof.normNat ℝ _ 1) (@Cash.Proof.ajs ℝ _ _ _))
                                      have q14 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (p a) 1 Cash.Proof.eps)
                                      have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                                      have q16 := Cash.Proof.mulL _ _ _ _ _ _ q15 q6 (@Cash.Proof.ajs ℝ _ _ _)
                                      have q17 := Cash.Proof.normMul _ _ _ _ _ q13 (@Cash.Proof.normAtom ℝ q4 (p a)) q16
                                      have q18 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (p (a ^ k) :)) (@Cash.Proof.normAtom ℝ q4 (p a)) (@Cash.Proof.ajs ℝ _ _ _)
                                      have q19 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (p a) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q20 := Cash.Proof.both _ _ _ _ _ _ _ q19 q8 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                      have q21 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q19 (@Cash.Proof.azr ℝ _ _)) q10
                                      have q22 := Cash.Proof.normSub _ _ _ _ _ q17 (Cash.Proof.normNeg _ _ _ q18 q20) q21
                                      have q23 := fun (q12 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ q22 q12
                                      have q25 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (p a) 1 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q26 := Cash.Proof.both _ _ _ _ _ _ _ q25 q19 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                      have q27 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (p a) 1 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)))
                                      have q28 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (p a) 1 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (p
                                        (a ^ k)) 1 Cash.Proof.eps) :)
                                      have q29 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q19 q27) q28
                                      have q30 := Cash.Proof.normSub _ _ _ _ _ q18 (Cash.Proof.normNeg _ _ _ q17 q26) q29
                                      have q31 := fun (q24 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ q30 q24
                                      have q33 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (p a) 1 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps))
                                      have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q33 rfl
                                      have q35 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (p (a ^ k)) 1 Cash.Proof.eps :)
                                      have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q35 rfl
                                      have q37 := Cash.Proof.heqMul _ _ _ q11 (Cash.Proof.mulL _ _ _ _ _ _ q34 q36 q28)
                                      have q39 := fun (q32 : (Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (p a) 1 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps))) (Cash.Proof.leaf
                                        ⟨0, 1, 0⟩ (Cash.Proof.pre (p (a ^ k)) 1 Cash.Proof.eps))) :)) => have q38 := (Cash.Proof.hadd _ _ _ _ _ q32 q37 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q25 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                        (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q38 :)
                                      have q42 := fun (q1 : ¬q2 = q3) => have q40 := (Or.resolve_left (Or.imp q23 q31 (Cash.Proof.neCases _ _ _ q1)) q39 :); have q41 := (Cash.Proof.hadd _ _ _ _ _ q11 q40
                                        (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q25 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q41 :)
                                      exact Classical.byContradiction q42)
  induction h with
  | one => simp [h1]
  | pow h e => simpa [hk,← mul_assoc] using h.mul_const (p e)
  | mul _ _ ia ib => simpa only [hp,mul_add,map_add] using ia.add ib

lemma nonneg (h : Rate P a x) : 0 ≤ x := by
  induction h with
  | one => rfl
  | pow h e =>
    exact smul_nonneg (ge_of_tendsto' h (fun n => by (set_option backward.isDefEq.respectTransparency false in
                                                      rename_i qi1 _
                                                      have q3 := @Cash.Rules.natNonneg ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (qi1 n)
                                                      have q7 := fun (q1 : ¬0 ≤ P.ρ n * Nat.cast (qi1 n)) => have q2 : (0 : ℝ) < (P.ρ n) := ((@Market.ρpos V S P n) :); have q4 : (0 : ℝ) ≤ (Nat.cast (qi1 n)) := (q3 :);
                                                        have q5 : ((P.ρ n * Nat.cast (qi1 n)) : ℝ) < 0 := ((not_le.mp q1) :);
                                                        (lt_irrefl _ (by linear_combination (mul_nonneg (le_of_lt (sub_pos.mpr q2)) (sub_nonneg.mpr q4)) + q5 : (0 : ℝ) < 0) :)
                                                      exact Classical.byContradiction q7))) (lot_nn _)
  | mul _ _ ia ib => exact add_nonneg ia ib


lemma normal (h : Rate P a x) :
    ∀ᶠ s : Finset E in atTop, ∃ k : E → ℕ → ℕ,
      (∀ e, Tendsto (fun n => P.ρ n * k e n) P.ultra (𝓝 (x e))) ∧
      ∀ n, a n = ∏ e ∈ s, e ^ k e n := by
  classical
  induction h with
  | one =>
    exact Eventually.of_forall (fun _ => ⟨fun _ _ => 0, by simp⟩)
  | @pow k r h e =>
    filter_upwards [eventually_finset_mem_atTop e] with s hs
    refine ⟨fun i n => if e = i then k n else 0, fun i => ?_, fun n => ?_⟩
    · by_cases he : e = i
      · simpa [lot_apply,he] using h
      · simp [lot_apply,he]
    · simp [hs]
  | mul _ _ ia ib =>
    filter_upwards [ia,ib] with s h g
    obtain ⟨k,hk,ek⟩ := h
    obtain ⟨l,hl,el⟩ := g
    refine ⟨fun e n => k e n + l e n, fun e => ?_, fun n => ?_⟩
    · simpa [mul_add] using (hk e).add (hl e)
    · simp [ek,el,pow_add,Finset.prod_mul_distrib]

lemma equalize (h : Rate P a x) (g : Rate P b x) :
    ∃ c d, Rate P c 0 ∧ Rate P d 0 ∧ ∀ n, a n * c n = b n * d n := by
  obtain ⟨s, ⟨k,hk,ek⟩, l,hl,el⟩ := (h.normal.and g.normal).exists

  have aux {k l : E → ℕ → ℕ}
      (hk : ∀ e, Tendsto (fun n => P.ρ n * k e n) P.ultra (𝓝 (x e)))
      (hl : ∀ e, Tendsto (fun n => P.ρ n * l e n) P.ultra (𝓝 (x e))) :
      Rate P (fun n => ∏ e ∈ s, e ^ (l e n - k e n)) 0 := by
    have hdiff e :
        Tendsto (fun n => P.ρ n * (l e n - k e n : ℕ)) P.ultra (𝓝 0) := by
      have lim := ((hl e).sub (hk e)).max (tendsto_const_nhds (x := 0))
      rw [sub_self,max_self] at lim
      refine lim.congr (fun n => ?_)
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := P.ρ n * Nat.cast (l e n) - P.ρ n * Nat.cast (k e n)
       let q3 := max q2 0
       let q4 := P.ρ n * Nat.cast (l e n - k e n)
       let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       have q7 := Eq.trans (@Cash.Rules.castNatSub ℝ q6 (l e n) (k e n)) (@Cash.Proof.normAtom ℝ _ _)
       let q8 : ℝ := Nat.cast (l e n) - Nat.cast (k e n)
       let q9 := max q8 0
       let q10 := Cash.Proof.pre q9 1 Cash.Proof.eps
       have q11 := Cash.Proof.preL (P.ρ n) _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q10)
       have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 (@Eq.refl Bool true)
       have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (P.ρ n)) q7 q12
       let q14 := Cash.Proof.pre q3 1 Cash.Proof.eps
       have q15 := @Cash.Proof.cLeaf ℝ q6 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q15
       let q17 := Cash.Proof.pre (P.ρ n) 1 q10
       let q18 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
       have q19 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) q18
       have q21 := fun (q5 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q4) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q13 q16 q19) q5
       have q23 := @Cash.Proof.cLeaf ℝ q6 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q24 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q14) (Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
       have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (Cash.Proof.normNeg _ _ _ q13 q23) q24
       have q26 := fun (q22 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q3) => Cash.Proof.certify _ _ _ _ q25 q22
       let q29 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
       have q30 := And.left (And.right (@Cash.Rules.max_rule ℝ q6 q8 0))
       have q31 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q9 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q9) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q30
       have q32 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q33 := Cash.Proof.preR (P.ρ n) _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q10)
       have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
       have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q17) rfl
       have q37 := And.left (And.right (@Cash.Rules.max_rule ℝ q6 q2 0))
       have q38 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
         (@Cash.Proof.azr ℝ _ _)) q37
       have q40 := @Cash.Proof.cLeaf ℝ q6 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q44 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (Nat.cast (l e n)) 1 Cash.Proof.eps)
       have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (P.ρ n) _ _ _ 1 q44) rfl
       have q46 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (P.ρ n)) (@Cash.Proof.normAtom ℝ q6 (Nat.cast (l e n))) q45
       have q47 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (Nat.cast (k e n)) 1 Cash.Proof.eps)
       have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (P.ρ n) _ _ _ 1 q47) rfl
       have q49 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (P.ρ n)) (@Cash.Proof.normAtom ℝ q6 (Nat.cast (k e n))) q48
       have q50 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (P.ρ n) 1 (Cash.Proof.pre (Nat.cast (k e n)) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q51 := Cash.Proof.normSub _ _ _ _ _ q46 (Cash.Proof.normNeg _ _ _ q49 q50) (@Cash.Proof.ajs ℝ _ _ _)
       have q52 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (P.ρ n) 1 (Cash.Proof.pre (Nat.cast (k e n)) 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q53 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (P.ρ n) 1 (Cash.Proof.pre (Nat.cast (l e n)) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q54 := Cash.Proof.both _ _ _ _ _ _ _ q52 q53 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q55 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (Cash.Proof.normNeg _ _ _ q51 q54) (@Cash.Proof.ajs ℝ _ _ _)
       have q56 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q55 (And.left (@Cash.Rules.max_rule ℝ q6 q2 0))
       have q58 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Nat.cast (k e n)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q59 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast (k e n))) q58
       have q60 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast (l e n)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast (k e n)) 1 Cash.Proof.eps))
       have q61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast (l e n))) q59 q60
       have q62 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q9) q32
       have q63 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast (l e n)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast (k e n)) 1 Cash.Proof.eps))) q29
       have q65 := fun (q57 : q9 = q8) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q61 q62 q63) q57
       have q67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q62 (@Cash.Proof.azl ℝ q6 q29)
       have q69 := fun (q66 : q9 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q67 q66
       have q70 := And.right (And.right (@Cash.Rules.max_rule ℝ q6 q8 0))
       have q74 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q10) rfl
       have q75 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Nat.cast (l e n)) 1 Cash.Proof.eps)
       have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q75 rfl
       have q77 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Nat.cast (k e n)) 1 Cash.Proof.eps)
       have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q77 rfl
       have q79 := Cash.Proof.mulL _ _ _ _ _ _ q76 q78 (@Cash.Proof.aj ℝ _ _ _)
       have q80 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast (l e n)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast
         (k e n)) 1 Cash.Proof.eps)))
       have q82 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (P.ρ n) _ _ _ 1 q75) rfl
       have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (P.ρ n) _ _ _ 1 q77) rfl
       have q84 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (P.ρ n) 1 (Cash.Proof.pre (Nat.cast (l e n)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (P.ρ n) 1 (Cash.Proof.pre (Nat.cast
         (k e n)) 1 Cash.Proof.eps)))
       have q85 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (P.ρ n) 1 (Cash.Proof.pre (Nat.cast (k e n)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
         (P.ρ n) 1 (Cash.Proof.pre (Nat.cast (l e n)) 1 Cash.Proof.eps))))
       have q86 := Cash.Proof.mulL _ _ _ _ _ _ q34 (Cash.Proof.mulL _ _ _ _ _ _ q82 q83 q84) q85
       have q87 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (P.ρ n) 1 (Cash.Proof.pre (Nat.cast (k e n)) 1 Cash.Proof.eps))
       have q88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q87 (@Eq.refl Bool true)
       have q89 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (P.ρ n) 1 (Cash.Proof.pre (Nat.cast (l e n)) 1 Cash.Proof.eps))
       have q90 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q89 (@Eq.refl Bool true)
       have q91 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (P.ρ n) 1 (Cash.Proof.pre (Nat.cast (k e n)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (P.ρ n) 1 (Cash.Proof.pre (Nat.cast
         (l e n)) 1 Cash.Proof.eps)))
       have q92 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q17) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (P.ρ n) 1 (Cash.Proof.pre (Nat.cast (k e n)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
         (P.ρ n) 1 (Cash.Proof.pre (Nat.cast (l e n)) 1 Cash.Proof.eps))))
       have q93 := Cash.Proof.mulL _ _ _ _ _ _ q36 (Cash.Proof.mulL _ _ _ _ _ _ q88 q90 q91) q92
       have q98 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q99 := fun (q27 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) q18)) => have q39 := (Cash.Proof.hadd _ _ _ _ _ q27 q38 (@Cash.Proof.left1 ℝ _ _ q18 _ _ _ (@Cash.Proof.cLeaf ℝ _ q14 _ _
         (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) :); have q42 := (fun (q28 : Cash.Proof.Holds Cash.Proof.Kind.ge q29) => have q35 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q31 q28 q32) q34 :);
         have q41 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q35 q36) q39 q40 :); (Cash.Proof.hfalse q41 :) :); have q97 := (fun (q43 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)) =>
         have q73 := (fun (q71 : Cash.Proof.Holds Cash.Proof.Kind.eq q29) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q29 _ _ q71 q43 (@Cash.Proof.cLeaf ℝ _ q10 _ _ (@Eq.refl Bool true))) :); have q81 := (Cash.Proof.heqMul _ _ _
         (Or.resolve_right (Or.imp q65 q69 q70) q73) (Cash.Proof.mulL _ _ _ _ _ _ q74 q79 q80) :); have q94 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q81 q86) q93 :); have q95 := (Cash.Proof.hadd _ _ _ _ _ q27 q94
         (@Cash.Proof.both ℝ _ _ q18 _ _ _ _ _ q23 (@Cash.Proof.ajs ℝ _ q18 _) (@Cash.Proof.azl ℝ _ _)) :); have q96 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q56 q95 (@Cash.Proof.both ℝ _ _ _ _ q18 _ _ _
         (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q50 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q15 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q96 :) :);
         (Or.elim (Cash.Proof.branchWeak _ _ q98) q42 q97 :)
       have q101 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q102 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (P.ρ n) 1 Cash.Proof.eps))
       have q103 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (P.ρ n)) q101 q102
       have q104 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q103 (@Market.ρpos V S P n)
       have q105 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Nat.cast (l e n)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q106 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Nat.cast (k e n)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q107 := Cash.Proof.both _ _ _ _ _ _ _ q105 q106 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q108 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q9) (Cash.Proof.normNeg _ _ _ q61 q107) q80
       have q109 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q108 (And.left (@Cash.Rules.max_rule ℝ q6 q8 0))
       have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (P.ρ n) _ _ _ 1 q44) rfl
       have q111 := Cash.Proof.mulR _ _ _ _ _ _ q12 (Cash.Proof.mulR _ _ _ _ _ _ q110 q48 q84) q85
       let q113 := max q2 0
       have q115 := fun (q112 : q113 = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ q2 q3 _ q18 _ q51 q16 (@Cash.Proof.aj ℝ _ _ q18)) q112
       have q117 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q16 (@Cash.Proof.azl ℝ q6 q18)
       have q119 := fun (q116 : q113 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q117 q116
       have q120 := And.right (And.right (@Cash.Rules.max_rule ℝ q6 q2 0))
       have q122 := @Cash.Proof.cLeaf ℝ q6 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q127 := fun (q100 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q17) (Cash.Proof.leaf ⟨1, 0, 0⟩ q14))) => have q124 := (fun (q121 : Cash.Proof.Holds Cash.Proof.Kind.eq q18) =>
         have q123 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q121 (@Cash.Proof.hadd ℝ _ _ _ _ _ _ (@Cash.Proof.hmul ℝ _ _ _ _ _ _ q104 q31 q12) q100 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q23 (@Cash.Proof.azl ℝ _ _))) q122 :);
         (Cash.Proof.hfalse q123 :) :); have q125 := (Cash.Proof.hadd _ _ _ _ _ (Or.resolve_right (Or.imp q115 q119 q120) q124) q100 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ q18 _ _ _ q122 (@Cash.Proof.azr ℝ _ _)) q92) :);
         have q126 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q104 q109 q111) q125 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q23 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q50 (@Cash.Proof.cLeaf ℝ _ _ _ _
         (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q126 :)
       have q129 := fun (q1 : ¬q3 = q4) => Or.elim (Or.imp q21 q26 (Cash.Proof.neCases _ _ _ q1)) q99 q127
       exact Classical.byContradiction q129)
    simpa using prod (s := s) (fun e _ => pow (hdiff e) e)
  refine ⟨_,_,aux hk hl,aux hl hk, fun n => ?_⟩
  simp only [ek,el,← Finset.prod_mul_distrib,← pow_add,show ∀ i j : ℕ, i + (j - i) = max i j from by omega]
  simp [max_comm]

end Rate

lemma Market.exists_rate (P : Market V S) {r : ℝ} (hr : 0 ≤ r) :
    ∃ k : ℕ → ℕ, Tendsto (fun n => P.ρ n * k n) P.ultra (𝓝 r) := by
  refine ⟨fun n => ⌊r / P.ρ n⌋₊, ?_⟩
  have h := tendsto_const_nhds.sub (a := r) P.ρsmall
  rw [sub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun n => by (set_option backward.isDefEq.respectTransparency false in
                  let q2 := P.ρ n
                  let q3 := r / q2
                  let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                  let q5 := Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps
                  have q6 := Cash.Proof.preL r _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q5)
                  have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
                  have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 r) (@Cash.Proof.normAtom ℝ q4 (q2⁻¹)) q7
                  let q9 := Cash.Proof.pre r 1 q5
                  have q10 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q11 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 r q2) q8) q10
                  let q12 : ℝ := Int.cast ⌊q3⌋
                  have q13 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q12) (@Cash.Proof.normOne ℝ q4) (@Cash.Proof.ajs ℝ _ _ _)
                  let q14 := Cash.Proof.pre q12 1 Cash.Proof.eps
                  let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                  let q16 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                  have q17 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q16 q15)
                  have q18 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q15 q16) q17
                  have q19 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q13 q11 q18) (And.right (Cash.Rules.realFloor q3))
                  have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                  let q21 := Cash.Proof.pre q2 1 Cash.Proof.eps
                  have q22 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q21)
                  have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q20 q22
                  have q24 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q23 (@ρpos V S P n)
                  have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q21) rfl
                  have q26 := @Cash.Proof.preR ℝ _ q2 q9 Cash.Proof.eps q9 1 (@Cash.Proof.epsR ℝ q4 q9)
                  have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q26 (@Eq.refl Bool true)
                  have q28 := @Cash.Proof.preR ℝ _ q2 q14 Cash.Proof.eps q14 1 (@Cash.Proof.epsR ℝ q4 q14)
                  have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 (@Eq.refl Bool true)
                  let q30 := Cash.Proof.pre q2 1 q9
                  let q31 := Cash.Proof.pre q2 1 q14
                  have q32 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q30) (Cash.Proof.leaf ⟨1, 0, 0⟩ q31)
                  have q33 := Cash.Proof.mulL _ _ _ _ _ _ q25 (Cash.Proof.mulL _ _ _ _ _ _ q27 q29 q32) (@Cash.Proof.ajs ℝ _ _ _)
                  have q35 := @Cash.Proof.cLeaf ℝ q4 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q36 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q35
                  let q37 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
                  have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q36 (@Cash.Proof.azl ℝ q4 q37)
                  have q40 := fun (q34 : q2 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q38 q34
                  have q42 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q5)
                  have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 rfl
                  have q44 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 (q2⁻¹)) q43
                  let q45 := Cash.Proof.pre q2 1 q5
                  have q46 := @Cash.Proof.cLeaf ℝ q4 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (Cash.Proof.normNeg _ _ _ q44 q46) (@Cash.Proof.aj ℝ _ _ _)
                  have q49 := fun (q41 : q2 * q2⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q47 q41
                  have q50 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 q2))
                  have q52 := @Cash.Proof.cLeaf ℝ q4 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q54 := fun (q51 : Cash.Proof.Holds Cash.Proof.Kind.eq q37) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q51 q24 q52)
                  have q55 := Or.resolve_left (Or.imp q40 q49 (And.right (And.right q50))) q54
                  have q56 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre r 1 Cash.Proof.eps)
                  have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
                  have q58 := Cash.Proof.preR r _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q5)
                  have q59 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q58) (@Eq.refl Bool true)
                  have q60 := Cash.Proof.mulL _ _ _ _ _ _ q57 q59 (@Cash.Proof.aj ℝ _ _ _)
                  have q61 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre r 1 Cash.Proof.eps)
                  have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q61 rfl
                  have q63 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q30) (@Eq.refl Bool true)
                  have q64 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q30)
                  have q65 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q55 q60) (Cash.Proof.mulL _ _ _ _ _ _ q62 q63 q64)
                  have q66 := Eq.trans (Cash.Rules.realNFloor q3) (@Eq.trans ℝ _ _ _ (@Cash.Rules.castIntToNat ℝ _ _) (@Cash.Proof.normAtom ℝ _ _))
                  let q67 := max q12 0
                  let q68 := Cash.Proof.pre q67 1 Cash.Proof.eps
                  have q69 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q68)
                  have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 (@Eq.refl Bool true)
                  have q71 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q66 q70
                  let q72 := Cash.Proof.pre q2 1 q68
                  have q73 := @Cash.Proof.cLeaf ℝ q4 q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q74 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normSub ℝ _ r q2 _ q37 _ (@Cash.Proof.normAtom ℝ q4 r) q36 (@Cash.Proof.aj ℝ _ _ q37)) (Cash.Proof.normNeg _ _ _ q71 q73) (@Cash.Proof.left1 ℝ _ _ q37 _ _ _
                    (@Cash.Proof.ajs ℝ _ q37 _) (@Cash.Proof.aj ℝ _ _ _))
                  have q77 := @Cash.Proof.cLeaf ℝ q4 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  let q78 := Cash.Proof.leaf ⟨1, 0, 0⟩ q68
                  let q79 := Cash.Proof.leaf ⟨0, 1, 0⟩ q68
                  have q80 := @Cash.Proof.normNeg ℝ _ q67 q78 q79 (@Cash.Proof.normAtom ℝ q4 q67) q77
                  have q81 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q12) q80 (@Cash.Proof.ajs ℝ q4 q15 q79)
                  have q83 := fun (q76 : q67 = q12) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q81 q76
                  have q85 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q80 (@Cash.Proof.azl ℝ q4 q79)
                  have q87 := fun (q84 : q67 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q85 q84
                  have q88 := And.right (And.right (@Cash.Rules.max_rule ℝ q4 q12 0))
                  have q90 := @Cash.Proof.cLeaf ℝ q4 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q91 := @Cash.Proof.normNeg ℝ _ q12 q15 (Cash.Proof.leaf ⟨0, 1, 0⟩ q14) (@Cash.Proof.normAtom ℝ q4 q12) q90
                  have q92 := @Cash.Proof.aj ℝ q4 q78 (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
                  have q93 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q67) q91 q92
                  have q94 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q93 (And.left (@Cash.Rules.max_rule ℝ q4 q12 0))
                  have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                  have q96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q45) (@Eq.refl Bool true)
                  have q97 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q45)
                  have q98 := Cash.Proof.heqMul _ _ _ q55 (Cash.Proof.mulL _ _ _ _ _ _ q95 q96 q97)
                  have q99 := Cash.Proof.hadd _ _ _ _ _ q94 q98 (@Cash.Proof.left0 ℝ _ q78 _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ q78 _ _ (@Cash.Proof.aj ℝ _ q78 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                  have q100 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                  have q101 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q67) q100 (@Cash.Proof.azr ℝ q4 q78)
                  have q102 := And.left (And.right (@Cash.Rules.max_rule ℝ q4 q12 0))
                  have q103 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q101 q102
                  have q107 := fun (q105 : 0 < q2⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (q2⁻¹)) q100 (@Cash.Proof.azr ℝ _ _)) q105
                  have q110 := fun (q108 : q2 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q38 q108
                  have q113 := fun (q111 : Cash.Proof.Holds Cash.Proof.Kind.ge q37) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q111 q24 q52)
                  have q114 := Or.resolve_right (Or.imp q107 q110 (And.left q50)) q113
                  have q115 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q42 rfl
                  have q116 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) (Cash.Proof.leaf ⟨0, 1, 0⟩ q45)
                  have q120 := @Cash.Proof.cLeaf ℝ q4 q68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q123 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q68) (@Eq.refl Bool true)
                  have q124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q14) rfl
                  have q125 := @Cash.Proof.mulL ℝ _ q79 q15 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q78 (Cash.Proof.leaf ⟨0, 1, 0⟩ q14) (Cash.Proof.node q78 (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)) q123 q124 q92
                  have q127 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q68)
                  have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q127 rfl
                  have q129 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q28 rfl
                  have q130 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q72) (Cash.Proof.leaf ⟨0, 1, 0⟩ q31)
                  have q135 := fun (q1 : ¬r - q2 ≤ q2 * Nat.cast ⌊q3⌋₊) => have q75 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q74 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q104 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _
                    (Cash.Proof.hmul _ _ _ _ _ q24 q103 q70) q75 (@Cash.Proof.right1 ℝ _ _ _ _ q37 _ (@Cash.Proof.right0 ℝ _ _ q37 _ _ q37 q73 (@Cash.Proof.azl ℝ q4 q37)) (@Cash.Proof.aj ℝ _ _ q37)) :);
                    have q117 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q104 q114 (Cash.Proof.mulL _ _ _ _ _ _ q7 q115 q116) :); have q118 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q117 q19 (@Cash.Proof.both ℝ _ _ _ _ _ _ q15 _
                    (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.right0 ℝ _ q16 q15 _ _ q15 q10 (@Cash.Proof.azl ℝ _ q15)) (@Cash.Proof.aj ℝ _ _ q15)) :); have q119 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q99 q118
                    (@Cash.Proof.both ℝ _ _ _ _ q15 q78 _ q78 (@Cash.Proof.both ℝ _ _ _ _ _ _ q78 q78 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.left1 ℝ _ q78 _ _ _ q78 q46 (@Cash.Proof.azr ℝ q4 q78))
                    (@Cash.Proof.azl ℝ _ q78)) (@Cash.Proof.cLeaf ℝ _ q14 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ q4 q78)) :); have q122 := (fun (q89 : Cash.Proof.Holds Cash.Proof.Kind.eq q79) =>
                    have q121 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q89 q119 q120 :); (Cash.Proof.hfalse q121 :) :); have q126 := (Cash.Proof.heqMul _ _ _ (Or.resolve_right (Or.imp q83 q87 q88) q122) q125 :);
                    have q131 := (Cash.Proof.heqMul _ _ _ q126 (Cash.Proof.mulL _ _ _ _ _ _ q128 q129 q130) :); have q132 := (Cash.Proof.hadd _ _ _ _ _ q75 q131 (@Cash.Proof.both ℝ _ _ _ _ _ _ q37 _ (@Cash.Proof.aj ℝ _ _ _)
                    (@Cash.Proof.left0 ℝ _ _ q37 _ _ q37 (@Cash.Proof.cLeaf ℝ _ q72 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 q37)) (@Cash.Proof.aj ℝ _ _ q37)) :); have q133 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q65 q132
                    (@Cash.Proof.right0 ℝ _ _ q37 _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ q37)) :);
                    have q134 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q19 q24 q33) q133 (@Cash.Proof.both ℝ _ _ _ _ q37 _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                    (@Cash.Proof.cLeaf ℝ _ q30 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q31 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) q35 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q134 :)
                  exact Classical.byContradiction q135)) (fun n => by (set_option backward.isDefEq.respectTransparency false in
                                                                       let q2 := P.ρ n
                                                                       let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                       let q5 : ℝ := Int.cast ⌊r / q2⌋
                                                                       let q6 := max q5 0
                                                                       have q7 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q6 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q6) q7
                                                                       have q9 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q6 1 Cash.Proof.eps))
                                                                       have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q5) q8 q9
                                                                       have q12 := fun (q3 : q6 = q5) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q10 q3
                                                                       have q15 := fun (q13 : q6 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ q6 _ _ _ (@Cash.Proof.normZero ℝ _) q8
                                                                         (@Cash.Proof.azl ℝ _ _)) q13
                                                                       have q16 := And.right (And.right (@Cash.Rules.max_rule ℝ q4 q5 0))
                                                                       have q18 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps)
                                                                       have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL r _ _ _ 1 q18) rfl
                                                                       have q20 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 r) (@Cash.Proof.normAtom ℝ q4 (q2⁻¹)) q19
                                                                       have q21 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q5 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q5) q21
                                                                       have q23 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                         (Cash.Proof.pre q5 1 Cash.Proof.eps))
                                                                       have q24 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 r q2) q20) q22 q23
                                                                       have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 (And.left (Cash.Rules.realFloor (r / q2)))
                                                                       have q26 := Eq.trans (Cash.Rules.realNFloor (r / q2)) (@Eq.trans ℝ _ q6 _ (@Cash.Rules.castIntToNat ℝ _ _) (@Cash.Proof.normAtom ℝ q4 q6))
                                                                       have q27 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre q6 1 Cash.Proof.eps)
                                                                       have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q27) (@Eq.refl Bool true)
                                                                       have q29 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q26 q28
                                                                       have q30 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 r) q30
                                                                       have q32 := Cash.Proof.normSub _ _ _ _ _ q29 q31 (@Cash.Proof.aj ℝ _ _ _)
                                                                       have q36 := fun (q34 : 0 < q2⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (q2⁻¹))
                                                                         (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q34
                                                                       let q38 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                                                       have q39 := @Cash.Proof.cLeaf ℝ q4 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q40 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q39
                                                                       let q41 := Cash.Proof.leaf ⟨0, 1, 0⟩ q38
                                                                       have q42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q40 (@Cash.Proof.azl ℝ q4 q41)
                                                                       have q44 := fun (q37 : q2 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q42 q37
                                                                       have q45 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 q2))
                                                                       have q47 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                       have q48 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q38)
                                                                       have q49 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q47 q48
                                                                       have q50 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q49 (@ρpos V S P n)
                                                                       have q51 := @Cash.Proof.cLeaf ℝ q4 q38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q53 := fun (q46 : Cash.Proof.Holds Cash.Proof.Kind.ge q41) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q46 q50 q51)
                                                                       have q54 := Or.resolve_right (Or.imp q36 q44 (And.left q45)) q53
                                                                       have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q2 _ _ _ 1 (@Cash.Proof.preL ℝ _ q6 _ _ _ 1 q18)) rfl
                                                                       have q56 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL r _ _ _ 1 q18) rfl
                                                                       have q57 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre q6 1 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps)))) (Cash.Proof.leaf
                                                                         ⟨0, 1, 0⟩ (Cash.Proof.pre r 1 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps)))
                                                                       have q61 := fun (q59 : q2 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q42 q59
                                                                       have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q18) rfl
                                                                       have q64 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 (q2⁻¹)) q63
                                                                       have q65 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q66 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (Cash.Proof.normNeg _ _ _ q64 q65) (@Cash.Proof.aj ℝ _ _ _)
                                                                       have q68 := fun (q62 : q2 * q2⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q66 q62
                                                                       have q71 := fun (q69 : Cash.Proof.Holds Cash.Proof.Kind.eq q41) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q69 q50 q51)
                                                                       have q72 := Or.resolve_left (Or.imp q61 q68 (And.right (And.right q45))) q71
                                                                       have q73 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps)
                                                                       have q74 := Cash.Proof.preL q2 _ _ _ 1 (Cash.Proof.preR q6 _ _ _ 1 q73)
                                                                       have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q74 (@Eq.refl Bool true)
                                                                       have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
                                                                       have q77 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q6 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre q6 1
                                                                         (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps))))
                                                                       have q78 := Cash.Proof.heqMul _ _ _ q72 (Cash.Proof.mulL _ _ _ _ _ _ q76 q75 q77)
                                                                       have q83 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps))
                                                                       have q84 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 r) q47 q83
                                                                       have q85 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q84 hr
                                                                       have q88 := fun (q1 : ¬q2 * Nat.cast ⌊r / q2⌋₊ ≤ r) => have q33 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q32 (@Cash.Proof.negLE ℝ _ _ r q1) :);
                                                                         have q58 := (Cash.Proof.hmul _ _ _ _ _ q33 q54 (Cash.Proof.mulL _ _ _ _ _ _ q55 q56 q57) :); have q79 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q58 q78
                                                                         (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) :);
                                                                         have q80 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q25 q79 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
                                                                         (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q82 := (fun (q17 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node
                                                                         (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q6 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 1 Cash.Proof.eps)))) =>
                                                                         have q81 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q17 q80 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q21
                                                                         (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q81 :) :); have q86 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _
                                                                         (Cash.Proof.hmul _ _ _ _ _ q85 q54 q19) q79 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) :);
                                                                         have q87 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Or.resolve_left (Or.imp q12 q15 q16) q82) q86 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) :);
                                                                         (Cash.Proof.hfalse q87 :)
                                                                       exact Classical.byContradiction q88))


lemma Market.realize (P : Market V S) {x : Stock E} (hx : 0 ≤ x) :
    ∃ a, Rate P a x := by
  choose k hk using fun e => P.exists_rate (hx e)
  rw [(on_support x).expand]
  exact ⟨_, Rate.prod (fun e _ => Rate.pow (hk e) e)⟩

end OAI.NumberTheory.RankCircuits.PF
