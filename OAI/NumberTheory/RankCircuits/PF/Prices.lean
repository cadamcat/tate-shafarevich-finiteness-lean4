-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.PF.Stable
public import OAI.NumberTheory.RankCircuits.QPrice.Basic

/-! Tangency and differences using actual QPrices. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}

open OAI.NumberTheory.ExtendedRiemannHypothesis

section

variable {v : AbsoluteValue K ℝ} {na k} (p : QPrice S v na k)

def value : Goods S K → ℝ := descend (fun L T => p.real L T)

lemma value_pack [Finite X] (L : Layout S X) {T : X → K} (ht : T ≠ 0) :
    value p (pack L ht) = p.real L T := by
  let := Fintype.ofFinite X
  refine descend_pack _ ?_ L ht
  intro X Y _ _ L N T U _ _ e he h
  unfold QPrice.real
  rw [p.val_equiv e he h]

lemma value_mul (a b : Goods S K) :
    value p (a*b) = value p a + value p b := by
  obtain ⟨X,_,L,T,ht,rfl⟩ := presentation a
  obtain ⟨Y,_,N,U,hu,rfl⟩ := presentation b
  rw [pack_mul,value_pack,value_pack,value_pack,p.real_tmul L N ht hu]

lemma value_pow (a : Goods S K) (n : ℕ) :
    value p (a^n) = n * value p a := by
  induction n with
  | zero => have h := value_mul p 1 1; rw [one_mul] at h; rw [pow_zero]; (set_option backward.isDefEq.respectTransparency false in
                                                                          rename_i qi1
                                                                          let q2 := value p 1
                                                                          let q3 := Nat.cast 0 * value p a
                                                                          let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                          let q5 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                                                          have q6 := @Cash.Proof.aLeaf ℝ q4 q5 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ q2 q2 _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normAtom ℝ _ q2)
                                                                            (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) (@Cash.Proof.normNeg ℝ _ q2 _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) q6
                                                                          have q8 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.eq _ _ _ q7 h
                                                                          have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                                          have q11 := @Cash.Proof.mzl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (value p a) 1 Cash.Proof.eps))
                                                                          have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNatZero ℝ q4) (@Cash.Proof.normAtom ℝ q4 (value p a)) q11
                                                                          have q13 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q13
                                                                          have q15 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                                                          have q17 := fun (q10 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q12 q14 q15) q10
                                                                          have q20 := fun (q18 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q2 q3 _ _ _ (@Cash.Proof.normAtom ℝ q4 q2)
                                                                            (@Cash.Proof.normNeg ℝ _ q3 _ _ q12 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q18
                                                                          have q22 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                                          have q24 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q8 q9) q23
                                                                          have q26 := fun (q21 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q21 q24 q22)
                                                                          have q29 := fun (q1 : ¬q2 = q3) => have q27 := (Or.resolve_left (Or.imp q17 q20 (Cash.Proof.neCases _ _ _ q1)) q26 :); have q28 := (Cash.Proof.hadd _ _ _ _ _
                                                                            (Cash.Proof.heqMul _ _ _ q8 q9) q27 q22 :); (Cash.Proof.hfalse q28 :)
                                                                          exact Classical.byContradiction q29)
  | succ n ih => rw [pow_succ,value_mul]; (set_option backward.isDefEq.respectTransparency false in
                                           rename_i qi1
                                           let q2 := value p a
                                           let q3 := value p (a ^ n) + q2
                                           let q4 := Nat.cast (n + 1) * q2
                                           let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                           have q6 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)
                                           have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q2 _ _ _ 1 q6) rfl
                                           have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast n)) (@Cash.Proof.normAtom ℝ q5 q2) q7
                                           let q9 := Cash.Proof.pre (value p (a ^ n)) 1 Cash.Proof.eps
                                           have q10 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (value p (a ^ n))) q10
                                           let q12 := Cash.Proof.pre q2 1 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)
                                           let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                           let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                                           have q15 := Cash.Proof.normSub _ _ _ _ _ q8 q11 (@Cash.Proof.aj ℝ q5 q13 q14)
                                           have q16 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q15 ih
                                           have q18 := Eq.trans (@Cash.Rules.castNatAdd ℝ q5 n 1) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast n)) (@Cash.Proof.normNat ℝ _ 1) (@Cash.Proof.ajs ℝ _ _ _))
                                           let q19 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                           have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q19) rfl
                                           let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
                                           have q22 := Cash.Proof.mulL _ _ _ _ _ _ q20 q7 (@Cash.Proof.ajs ℝ q5 q21 q13)
                                           have q23 := Cash.Proof.normMul _ _ _ _ _ q18 (@Cash.Proof.normAtom ℝ q5 q2) q22
                                           have q24 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (value p (a ^ n))) (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.ajs ℝ _ _ q21)
                                           have q25 := @Cash.Proof.cLeaf ℝ q5 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q26 := Cash.Proof.both _ _ _ _ _ _ _ q25 q10 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q27 := Cash.Proof.left1 _ _ _ _ _ q25 (@Cash.Proof.azr ℝ q5 q13)
                                           have q28 := Cash.Proof.right0 _ _ _ _ _ q27 (@Cash.Proof.aj ℝ q5 q13 q14)
                                           have q29 := Cash.Proof.normSub _ _ _ _ _ q23 (Cash.Proof.normNeg _ _ _ q24 q26) q28
                                           have q30 := fun (q17 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q4) => Cash.Proof.certify _ _ _ _ q29 q17
                                           have q32 := @Cash.Proof.cLeaf ℝ q5 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           let q33 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                                           have q34 := @Cash.Proof.both ℝ _ q13 q21 q33 (Cash.Proof.leaf ⟨0, 1, 0⟩ q19) Cash.Proof.z Cash.Proof.z Cash.Proof.z q32 q25 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q35 := @Cash.Proof.right1 ℝ _ q33 (Cash.Proof.leaf ⟨0, 1, 0⟩ q19) q21 Cash.Proof.z q33 q25 (@Cash.Proof.azr ℝ q5 q33)
                                           let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                           have q37 := Cash.Proof.left0 _ _ _ _ _ q35 (@Cash.Proof.aj ℝ q5 q33 q36)
                                           have q38 := Cash.Proof.normSub _ _ _ _ _ q24 (Cash.Proof.normNeg _ _ _ q23 q34) q37
                                           have q39 := fun (q31 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q3) => Cash.Proof.certify _ _ _ _ q38 q31
                                           have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q12) (@Eq.refl Bool true)
                                           have q42 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q9) rfl
                                           have q43 := @Cash.Proof.mulL ℝ _ q13 q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q33 q36 (Cash.Proof.node q33 q36) q41 q42 (@Cash.Proof.aj ℝ q5 q33 q36)
                                           have q44 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q45 := Cash.Proof.both _ _ _ _ _ _ _ q32 q44 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q47 := fun (q40 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q13 q14)) => have q46 := (Cash.Proof.hadd _ _ _ _ _ q40 (Cash.Proof.heqMul _ _ _ q16 q43) q45 :);
                                             (Cash.Proof.hfalse q46 :)
                                           have q50 := fun (q1 : ¬q3 = q4) => have q48 := (Or.resolve_left (Or.imp q30 q39 (Cash.Proof.neCases _ _ _ q1)) q47 :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q16 q48 q45) :)
                                           exact Classical.byContradiction q50)

end

namespace Session

abbrev Prices (s : Session P K) := QPrice S s.v s.na s.k

open scoped Classical


private def quoteVal (p : Goods S K → ℝ) [Finite X] (L : Layout S X) (T : X → K) :
    WithBot ℝ :=
  if ht : T ≠ 0 then (p (pack L ht) : ℝ) else (⊥ : WithBot ℝ)

variable [Fintype V] [Nonempty V] [Fintype S] [Nonempty S]

private def price {s : Session P K} {p} (hp : s.Stable p) : s.Prices where
  val := quoteVal p
  val_eq_bot := by simp [quoteVal]
  val_tmul := by
    intro X Y _ _ L N T U
    rcases eq_or_ne T 0 with rfl|ht
    · rw [show tmul 0 U = (0 : X × Y → K) by ext; simp]
      simp [quoteVal]
    rcases eq_or_ne U 0 with rfl|hu
    · rw [show tmul T 0 = (0 : X × Y → K) by ext; simp]
      simp [quoteVal]
    unfold quoteVal
    rw [dif_pos ht, dif_pos hu, dif_pos (tmul_ne_zero ht hu),
      ← pack_mul, hp.mul, WithBot.coe_add]
  val_smul := by
    intro X _ L z T
    rcases eq_or_ne T 0 with rfl|ht
    · simp [quoteVal]
    rcases eq_or_ne z 0 with rfl|hz
    · simp [quoteVal,logBot,scaleBot]
    unfold quoteVal
    rw [dif_pos ht,dif_pos (smul_ne_zero hz ht), hp.smul L ht hz]
    simp [logBot,scaleBot,hz,add_comm]
  mono_kernel := by
    intro X Y _ _ L N T U f hf hi he
    unfold quoteVal
    split
    · next hu =>
        have ht : T ≠ 0 := by rintro rfl; apply hu; ext; simp [he]
        rw [dif_pos ht, WithBot.coe_le_coe]
        exact hp.kernel ht hu hf hi he
    · exact bot_le

  binary _ _ := by
    refine ⟨P.fee, ?_⟩
    intro X _ L _ T U
    have hfee : (0 : WithBot ℝ) ≤ ↑P.fee := WithBot.coe_le_coe.mpr P.fee_pos.le
    rcases eq_or_ne T 0 with rfl|ht
    · rw [zero_add]
      exact (le_max_right ..).trans (le_add_of_nonneg_right hfee)
    rcases eq_or_ne U 0 with rfl|hu
    · rw [add_zero]
      exact (le_max_left ..).trans (le_add_of_nonneg_right hfee)
    unfold quoteVal
    rw [dif_pos ht,dif_pos hu]
    split
    · next ha =>
        rw [← WithBot.coe_max, ← WithBot.coe_add, WithBot.coe_le_coe]
        exact hp.add L ht hu ha
    · exact bot_le

lemma supports (s : Session P K) {B : Type*} [TopologicalSpace B] [CompactSpace B]
    [Nonempty B] {f : B → Stock (Goods S K)} {score : B → ℝ}
    (h : Auction f score) :
    ∃ (p : s.Prices) (a : B),
      (∀ b, s.Q (f b) + score b ≤ s.Q (f a) + score a) ∧
      (∀ b, bill (value p) (f b) + score b ≤ bill (value p) (f a) + score a) := by
  obtain ⟨p,a,hp,h1,h2⟩ := s.tangent h
  refine ⟨price hp,a,h1,?_⟩
  suffices value (price hp) = p by simpa only [this]
  funext g
  obtain ⟨X,_,L,T,ht,rfl⟩ := presentation g
  rw [value_pack]
  change (quoteVal p L T).unbotD 0 = _
  rw [quoteVal,dif_pos ht]
  rfl


lemma compare (s : Session P K) {x y : Stock (Goods S K)} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {c : ℝ} (h : ∀ p : s.Prices, bill (value p) x ≤ bill (value p) y + c) :
    s.Q x ≤ s.Q y + c := by
  by_contra! hh
  obtain ⟨d,hd,hd'⟩ := exists_between (show c < s.Q x - s.Q y from by (set_option backward.isDefEq.respectTransparency false in
                                                                       rename_i qi1 _ _ _ _
                                                                       let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                       have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Q s y) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Q s y)) q3
                                                                       have q5 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Q s x) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                                                         (Q s y) 1 Cash.Proof.eps))
                                                                       have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Q s x)) q4 q5
                                                                       have q7 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Q s y) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q8 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Q s x) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q9 := Cash.Proof.both _ _ _ _ _ _ _ q7 q8 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                       have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 c) (Cash.Proof.normNeg _ _ _ q6 q9) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                                                         (@Cash.Proof.aj ℝ _ _ _))
                                                                       have q12 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Q s y)) (@Cash.Proof.normAtom ℝ q2 c) (@Cash.Proof.ajs ℝ _ _ _)
                                                                       have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre c 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q14 := Cash.Proof.both _ _ _ _ _ _ _ q13 q3 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                       have q15 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Q s x) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                         (Cash.Proof.pre c 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Q s y) 1 Cash.Proof.eps)))
                                                                       have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Q s x)) (Cash.Proof.normNeg _ _ _ q12 q14) q15
                                                                       have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 hh
                                                                       have q19 := fun (q1 : ¬c < Q s x - Q s y) => have q11 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 (Cash.Proof.negLT _ _ _ q1) :);
                                                                         have q18 := (Cash.Proof.hadd _ _ _ _ _ q11 q17 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q14 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :);
                                                                         (Cash.Proof.hfalse q18 :)
                                                                       exact Classical.byContradiction q19))
  let f (t : unitInterval) := t.val • x + (1-t.val) • y
  let cost (t : unitInterval) := -t.val * d
  have ha : Auction f cost := by
    refine ⟨?_, fun t => ?_, by unfold cost; fun_prop, ?_⟩
    · exact ((Offers.const x).smul continuous_subtype_val).add
        ((Offers.const y).smul (continuous_const.sub continuous_subtype_val))
    · exact add_nonneg (smul_nonneg t.prop.1 hx) (smul_nonneg (sub_nonneg.mpr t.prop.2) hy)
    · intro a b t h0 h1
      have hm : t * a + (1-t)*b ∈ Set.Icc (0:ℝ) 1 := by
        constructor <;> (first
                         | (set_option backward.isDefEq.respectTransparency false in
                            let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                            have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q3
                            have q5 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
                            have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q4 q5
                            have q7 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q6 h1
                            have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                            have q9 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b.val 1 Cash.Proof.eps))
                            have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b.val) q8 q9
                            have q11 := And.left (@Subtype.prop ℝ (fun x => x ∈ unitInterval) b)
                            have q12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 q11
                            have q13 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre b.val 1 Cash.Proof.eps)
                            have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
                            have q15 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL t _ _ _ 1 q13) rfl
                            have q16 := Cash.Proof.mulL _ _ _ _ _ _ q14 q15 (@Cash.Proof.aj ℝ _ _ _)
                            have q17 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre a.val 1 Cash.Proof.eps)
                            have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 q17) rfl
                            have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) (@Cash.Proof.normAtom ℝ q2 a.val) q18
                            have q20 := Cash.Proof.normAdd _ _ _ _ _ q19 (@Cash.Proof.normMul ℝ _ _ _ _ _ _ q6 (@Cash.Proof.normAtom ℝ q2 b.val) q16) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                            have q21 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b.val 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q22 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 (Cash.Proof.pre a.val 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q23 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 (Cash.Proof.pre b.val 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                            have q25 := Cash.Proof.both _ _ _ _ _ _ _ q21 q24 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                            have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q20 q25) (@Cash.Proof.azl ℝ _ _)
                            have q28 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
                            have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q8 q28
                            have q30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q29 h0
                            have q31 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a.val 1 Cash.Proof.eps))
                            have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a.val) q8 q31
                            have q33 := And.left (@Subtype.prop ℝ (fun x => x ∈ unitInterval) a)
                            have q34 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 q33
                            have q37 := fun (q1 : ¬0 ≤ t * a.val + (1 - t) * b.val) => have q27 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q26 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                              have q35 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q27 (Cash.Proof.hmul _ _ _ _ _ q30 q34 q18) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                              (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q36 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q7 q12 q16) q35
                              (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q21 q23 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q36 :)
                            exact Classical.byContradiction q37)
                         | (set_option backward.isDefEq.respectTransparency false in
                            let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                            let q3 := Cash.Proof.pre t 1 Cash.Proof.eps
                            have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q4
                            have q6 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                            have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q5 q6
                            have q8 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q7 h1
                            have q9 := And.right (@Subtype.prop ℝ (fun x => x ∈ unitInterval) b)
                            let q10 := Cash.Proof.pre b.val 1 Cash.Proof.eps
                            have q11 := @Cash.Proof.cLeaf ℝ q2 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 b.val) q11
                            have q13 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
                            have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q12 q13
                            have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 q9
                            have q16 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q3) rfl
                            have q17 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q10)
                            have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q17 rfl
                            have q19 := Cash.Proof.mulR _ _ _ _ _ _ q16 q18 (@Cash.Proof.ajs ℝ _ _ _)
                            have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                            have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 q10) rfl
                            have q22 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 q10)) (Cash.Proof.leaf
                              ⟨0, 1, 0⟩ q3))
                            have q23 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q20 q21 q13) q19 q22
                            have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                            have q25 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                            have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q24 q25
                            have q27 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q26 h0
                            have q28 := And.right (@Subtype.prop ℝ (fun x => x ∈ unitInterval) a)
                            let q29 := Cash.Proof.pre a.val 1 Cash.Proof.eps
                            have q30 := @Cash.Proof.cLeaf ℝ q2 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 a.val) q30
                            have q32 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q29)
                            have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q31 q32
                            have q34 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q33 q28
                            have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q3) rfl
                            have q36 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q29)
                            have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q36 rfl
                            have q38 := Cash.Proof.mulR _ _ _ _ _ _ q35 q37 (@Cash.Proof.ajs ℝ _ _ _)
                            have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
                            have q40 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) (@Cash.Proof.normAtom ℝ q2 a.val) q39
                            have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q10) rfl
                            have q42 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q17 rfl
                            have q43 := Cash.Proof.mulL _ _ _ _ _ _ q41 q42 (@Cash.Proof.aj ℝ _ _ _)
                            have q44 := Cash.Proof.normMul _ _ _ _ _ q7 (@Cash.Proof.normAtom ℝ q2 b.val) q43
                            let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 q29)
                            let q46 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 q10)
                            have q47 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (Cash.Proof.node q45 q46)
                            have q48 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q2 q45 q46) q47
                            have q49 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q50 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q49
                            have q51 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q40 q44 q48) q50 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                            have q55 := fun (q1 : ¬t * a.val + (1 - t) * b.val ≤ 1) => have q52 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q51 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q53 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _
                              (Cash.Proof.hmul _ _ _ _ _ q27 q34 q38) q52 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ q45 q46 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.ajs ℝ _ _ q46) (@Cash.Proof.azl ℝ _ _))
                              (@Cash.Proof.aj ℝ _ _ _)) :); have q54 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q8 q15 q23) q53 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                              (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q49 (@Cash.Proof.cLeaf ℝ _ q10 _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.both ℝ _ _ _ q46 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                              (@Cash.Proof.cLeaf ℝ _ q3 _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q54 :)
                            exact Classical.byContradiction q55))
      refine ⟨⟨_,hm⟩,?_,?_⟩
      · dsimp [f]; module
      · dsimp [cost]; (set_option backward.isDefEq.respectTransparency false in
                       let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                       let q3 := Cash.Proof.pre a.val 1 Cash.Proof.eps
                       have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 a.val) q4
                       have q6 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre d 1 Cash.Proof.eps)
                       have q7 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL a.val _ _ _ 1 q6) rfl
                       have q8 := Cash.Proof.normMul _ _ _ _ _ q5 (@Cash.Proof.normAtom ℝ q2 d) q7
                       have q9 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre a.val 1 (Cash.Proof.pre d 1 Cash.Proof.eps))
                       have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL t _ _ _ 1 q9) rfl
                       have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q8 q10
                       let q12 := Cash.Proof.pre b.val 1 (Cash.Proof.pre d 1 Cash.Proof.eps)
                       have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 q12) rfl
                       have q14 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q12)
                       have q15 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                       let q16 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                       let q17 := Cash.Proof.pre t 1 q12
                       let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
                       have q19 := Cash.Proof.mulL _ _ _ _ _ _ q13 q15 (@Cash.Proof.ajs ℝ q2 q16 q18)
                       have q20 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q20
                       have q22 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
                       have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q21 q22
                       let q24 := Cash.Proof.pre b.val 1 Cash.Proof.eps
                       have q25 := @Cash.Proof.cLeaf ℝ q2 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 b.val) q25
                       have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL b.val _ _ _ 1 q6) rfl
                       have q28 := Cash.Proof.normMul _ _ _ _ _ q26 (@Cash.Proof.normAtom ℝ q2 d) q27
                       have q29 := Cash.Proof.normAdd _ _ _ _ _ q11 (Cash.Proof.normMul _ _ _ _ _ q23 q28 q19) (@Cash.Proof.right0 ℝ _ q18 q16 _ _ _ (@Cash.Proof.aj ℝ _ _ q18) (@Cash.Proof.aj ℝ _ _ q16))
                       have q30 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q3)
                       have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
                       have q32 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) (@Cash.Proof.normAtom ℝ q2 a.val) q31
                       have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q24) rfl
                       have q34 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q24)
                       have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q34 rfl
                       have q36 := Cash.Proof.mulL _ _ _ _ _ _ q33 q35 (@Cash.Proof.aj ℝ _ _ _)
                       have q37 := Cash.Proof.normMul _ _ _ _ _ q23 (@Cash.Proof.normAtom ℝ q2 b.val) q36
                       have q38 := Cash.Proof.normAdd _ _ _ _ _ q32 q37 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                       have q39 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 q3) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q40 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 q24) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q41 := Cash.Proof.both _ _ _ _ _ _ _ q39 q40 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                       have q42 := Cash.Proof.both _ _ _ _ _ _ _ q25 q41 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                       have q43 := Cash.Proof.preL t _ _ _ 1 (Cash.Proof.preL b.val _ _ _ 1 q6)
                       have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 rfl
                       have q45 := Cash.Proof.preL t _ _ _ 1 (Cash.Proof.preL a.val _ _ _ 1 q6)
                       have q46 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q45 rfl
                       let q47 := Cash.Proof.pre t 1 (Cash.Proof.pre a.val 1 (Cash.Proof.pre d 1 Cash.Proof.eps))
                       let q48 := Cash.Proof.leaf ⟨0, 1, 0⟩ q47
                       have q49 := Cash.Proof.mulL _ _ _ _ _ _ q46 q44 (@Cash.Proof.aj ℝ q2 q48 q18)
                       have q50 := @Cash.Proof.ajs ℝ q2 q16 (Cash.Proof.node q48 q18)
                       have q51 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q38 q42) (@Cash.Proof.normAtom ℝ q2 d) (Cash.Proof.mulL _ _ _ _ _ _ q27 q49 q50)
                       have q52 := @Cash.Proof.cLeaf ℝ q2 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q53 := @Cash.Proof.cLeaf ℝ q2 q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q54 := @Cash.Proof.cLeaf ℝ q2 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q55 := @Cash.Proof.both ℝ _ q48 q18 (Cash.Proof.leaf ⟨1, 0, 0⟩ q47) (Cash.Proof.leaf ⟨0, 1, 0⟩ q17) Cash.Proof.z Cash.Proof.z Cash.Proof.z q53 q54 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                       have q56 := Cash.Proof.both _ _ _ _ _ _ _ q55 q52 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                       have q57 := Cash.Proof.normSub _ _ _ _ _ q29 (Cash.Proof.normNeg _ _ _ q51 q56) q56
                       have q60 := fun (q1 : ¬t * (-a.val * d) + (1 - t) * (-b.val * d) ≤ -(t * a.val + (1 - t) * b.val) * d) => have q58 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q57 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                         have q59 := (Cash.Proof.hadd _ _ _ _ _ q58 (@Cash.Proof.hz ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z) :); (Cash.Proof.hfalse q59 :)
                       exact Classical.byContradiction q60)
  obtain ⟨p,t,h1,h2⟩ := s.supports ha

  specialize h2 0
  simp [f,cost] at h2
  have ht : t.val = 0 := by (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 _ _ _ _
                             let q2 := t.val
                             let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                             let q5 := Cash.Proof.pre q2 1 Cash.Proof.eps
                             have q6 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q6
                             let q8 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
                             have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q7 (@Cash.Proof.azl ℝ q4 q8)
                             have q10 := fun (q3 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 0) => Cash.Proof.certify _ _ _ _ q9 q3
                             have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                             have q13 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                             have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q12 q13
                             have q15 := fun (q11 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 q2) => Cash.Proof.certify _ _ _ _ q14 q11
                             have q17 := And.left (@Subtype.prop ℝ (fun x => x ∈ unitInterval) t)
                             have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 q17
                             have q19 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q21 := fun (q16 : Cash.Proof.Holds Cash.Proof.Kind.gt q8) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q16 q18 q19)
                             have q23 := @Cash.Proof.normAtom ℝ q4 (DFunLike.coe (bill (value p)) y)
                             have q24 := Cash.Proof.normAdd _ _ _ _ _ q23 (@Cash.Proof.normAtom ℝ q4 c) (@Cash.Proof.aj ℝ _ _ _)
                             have q25 := @Cash.Proof.normAtom ℝ q4 (DFunLike.coe (bill (value p)) x)
                             let q26 := Cash.Proof.pre (DFunLike.coe (bill (value p)) x) 1 Cash.Proof.eps
                             have q27 := @Cash.Proof.cLeaf ℝ q4 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             let q28 := Cash.Proof.pre (DFunLike.coe (bill (value p)) y) 1 Cash.Proof.eps
                             let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
                             let q30 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
                             have q31 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q29 q30) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps))
                             have q32 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q29 q30) q31
                             have q33 := Cash.Proof.normSub _ _ _ _ _ q24 (Cash.Proof.normNeg _ _ _ q25 q27) q32
                             have q34 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q33 (h p)
                             have q35 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q28)
                             have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
                             have q37 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q26)
                             have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q37 rfl
                             let q39 := Cash.Proof.pre q2 1 q28
                             let q40 := Cash.Proof.pre q2 1 q26
                             have q41 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q39) (Cash.Proof.leaf ⟨0, 1, 0⟩ q40)
                             have q42 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre c 1 Cash.Proof.eps)
                             have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q42) rfl
                             have q44 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q36 q38 q41) q43 (@Cash.Proof.ajs ℝ _ _ _)
                             have q45 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre c 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q46 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 c) q45
                             have q47 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps))
                             have q48 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 d) q46 q47
                             have q49 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q48 hd
                             have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q42) rfl
                             have q51 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre d 1 Cash.Proof.eps)
                             have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q51) rfl
                             have q53 := Cash.Proof.mulR _ _ _ _ _ _ q50 q52 (@Cash.Proof.aj ℝ _ _ _)
                             have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
                             let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
                             have q56 := @Cash.Proof.normMul ℝ _ q2 (DFunLike.coe (bill (value p)) x) (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) q55 (@Cash.Proof.normAtom ℝ q4 q2) q25 q54
                             have q57 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q8
                             have q58 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q7 q57
                             have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q28) rfl
                             have q60 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q35 rfl
                             let q61 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
                             have q62 := Cash.Proof.mulL _ _ _ _ _ _ q59 q60 (@Cash.Proof.aj ℝ q4 q29 q61)
                             let q63 := Cash.Proof.node q55 q61
                             have q64 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q55 q61) (@Cash.Proof.aj ℝ q4 q29 q63)
                             have q65 := Cash.Proof.normAdd _ _ _ _ _ q56 (Cash.Proof.normMul _ _ _ _ _ q58 q23 q62) q64
                             have q66 := Cash.Proof.normAdd _ _ _ _ _ q23 (@Cash.Proof.normMul ℝ _ q2 d _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 d) q52) (@Cash.Proof.aj ℝ _ q29 _)
                             have q67 := @Cash.Proof.cLeaf ℝ q4 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q68 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 (Cash.Proof.pre d 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q69 := Cash.Proof.both _ _ _ _ _ _ _ q67 q68 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                             let q70 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre d 1 Cash.Proof.eps))
                             have q71 := Cash.Proof.right0 _ _ _ _ _ q67 (@Cash.Proof.azl ℝ q4 q70)
                             have q72 := Cash.Proof.left0 _ _ _ _ _ q71 (@Cash.Proof.aj ℝ q4 q70 q63)
                             have q73 := Cash.Proof.normSub _ _ _ _ _ q65 (Cash.Proof.normNeg _ _ _ q66 q69) q72
                             have q74 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q73 h2
                             have q77 := fun (q1 : ¬q2 = 0) => have q22 := (Or.resolve_left (Or.imp q10 q15 (Cash.Proof.neCases _ _ _ q1)) q21 :); have q75 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _
                               (Cash.Proof.hmul _ _ _ _ _ q22 q49 q53) q74 (@Cash.Proof.right0 ℝ _ q70 q63 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q70 _ _ q68 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ q63)) :);
                               have q76 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q22 q34 q44) q75 (@Cash.Proof.both ℝ _ _ _ _ q63 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                               (@Cash.Proof.both ℝ _ _ _ q55 q61 _ _ _ (@Cash.Proof.cLeaf ℝ _ q40 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q39 _ _ rfl) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :);
                               (Cash.Proof.hfalse q76 :)
                             exact Classical.byContradiction q77)
  specialize h1 1
  simp [f,cost,ht] at h1
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _ _ _ _
   let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q3 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Q s y)) (@Cash.Proof.normAtom ℝ q2 d) (@Cash.Proof.ajs ℝ _ _ _)
   have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Q s x) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Q s x)) q4
   have q6 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Q s y) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
     (Q s x) 1 Cash.Proof.eps))
   have q7 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q3 q5 q6) h1
   have q8 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre d 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 d) q8
   have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Q s y) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Q s y)) q10
   have q12 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Q s x) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Q s y) 1 Cash.Proof.eps))
   have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Q s x)) q11 q12
   have q14 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Q s y) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps))
   have q15 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Q s y) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
     (Q s x) 1 Cash.Proof.eps))
   have q16 := Cash.Proof.normSub _ _ _ _ _ q13 q9 (Cash.Proof.left0 _ _ _ _ _ q14 q15)
   have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 hd'
   have q18 := Cash.Proof.hadd _ _ _ _ _ q7 q17 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q8 q10 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
   exact Classical.byContradiction (fun (q1 : ¬False) => Cash.Proof.hfalse q18))

lemma mono (s : Session P K) {x y : Stock (Goods S K)} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ p : s.Prices, bill (value p) x ≤ bill (value p) y) :
    s.Q x ≤ s.Q y := by
  simpa only [add_zero] using s.compare (c := 0) hx hy (by simpa only [add_zero])

omit [Fintype S] [Nonempty S] in
lemma Q_collapse (s : Session P K) {x : Stock (Goods S K)} (hx : 0 ≤ x)
    (f : S → S) (hf : f ∘ P.inc = P.inc) :
    s.Q x ≤ s.Q (ship (name f) x) := by
  obtain ⟨a,ha⟩ := P.realize hx
  apply le_of_tendsto_of_tendsto' (s.limit ha) (s.limit (ha.map (name f)))
  intro n
  refine mul_le_mul_of_nonneg_left ?_ (P.ρpos _).le
  obtain ⟨X,_,L,T,ht,e⟩ := presentation (a n)
  rw [e,name_pack,raw_pack,raw_pack]
  exact s.q_collapse ht f hf

omit [Fintype S] [Nonempty S] in
lemma Q_pattern (s : Session P K) (hk : s.k = 0) {r : ℝ} (hr : 0 ≤ r) :
    s.Q (r • lot (pack (P.L.map P.inc) (P.tensor_ne_zero K))) ≤ P.m * r := by
  obtain ⟨k,h⟩ := P.exists_rate hr
  apply le_of_tendsto_of_tendsto' (s.limit (.pow h _)) (h.const_mul _)

  intro n
  rw [pack_pow, raw_pack]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 := P.ρ n
   let q3 := q s (Layout.pow (Layout.map P.L P.inc) (k n)) (tpow (Market.tensor P K) (k n))
   let q4 := P.m
   let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q7 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
   have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q6 q7
   have q9 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q8 (@Market.ρpos V S P n)
   let q10 : ℝ := Cash.Proof.pre (Nat.cast (k n)) 1 Cash.Proof.eps
   have q11 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q10)
   have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
   have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) (@Cash.Proof.normAtom ℝ q5 (Nat.cast (k n))) q12
   let q14 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q15 := @Cash.Proof.cLeaf ℝ q5 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q15
   have q17 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 q10)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
   have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q13 q16 q17) (@q_pattern _ _ _ _ _ _ qi3 _ hk (k n))
   have q19 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q10)
   have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q4 _ _ _ 1 q19) (@Eq.refl Bool true)
   have q21 := @Cash.Proof.preL ℝ _ q2 Cash.Proof.eps q14 q14 1 (@Cash.Proof.epsL ℝ q5 q14)
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q21 (@Eq.refl Bool true)
   let q23 := Cash.Proof.pre q2 1 q10
   let q24 := Cash.Proof.pre q4 1 q23
   let q25 := Cash.Proof.pre q2 1 q14
   have q26 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q24) (Cash.Proof.leaf ⟨0, 1, 0⟩ q25)
   have q27 := Cash.Proof.hmul _ _ _ _ _ q9 q18 (Cash.Proof.mulR _ _ _ _ _ _ q20 q22 q26)
   have q28 := @Cash.Proof.preL ℝ _ q4 Cash.Proof.eps q23 q23 1 (@Cash.Proof.epsL ℝ q5 q23)
   have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 (@Eq.refl Bool true)
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
   have q31 := @Cash.Proof.normMul ℝ _ q2 (Nat.cast (k n)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (Cash.Proof.leaf ⟨1, 0, 0⟩ q23) (@Cash.Proof.normAtom ℝ q5 q2)
     (@Cash.Proof.normAtom ℝ q5 (Nat.cast (k n))) q30
   have q32 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) q31 q29
   have q33 := @Cash.Proof.cLeaf ℝ q5 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q34 := @Cash.Proof.normNeg ℝ _ (q4 * (q2 * Nat.cast (k n))) (Cash.Proof.leaf ⟨1, 0, 0⟩ q24) (Cash.Proof.leaf ⟨0, 1, 0⟩ q24) q32 q33
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
   have q36 := @Cash.Proof.normMul ℝ _ q2 q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q14) (Cash.Proof.leaf ⟨1, 0, 0⟩ q25) (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 q3) q35
   have q37 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q25) (Cash.Proof.leaf ⟨0, 1, 0⟩ q24)
   have q40 := fun (q1 : ¬q2 * q3 ≤ q4 * (q2 * Nat.cast (k n))) => have q38 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q36 q34 q37) (@Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q39 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q27 q38 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q33 (@Cash.Proof.cLeaf ℝ _ q25 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q39 :)
   exact Classical.byContradiction q40)

end Session
end OAI.NumberTheory.RankCircuits.PF
