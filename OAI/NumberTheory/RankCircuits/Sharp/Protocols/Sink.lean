-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Floor

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

open Filter

namespace Wing

variable (t : Wing)

/-- A narrow wing, suitable as kite base. -/
structure Narrow : Prop where
  left : t.b.a = t.a
  short : t.b.b ≤ (3/2)*t.a

theorem Narrow.high_a {t : Wing} (n : t.Narrow) :
    t.high.a = t.L*t.a := by rw [Wing.high_a,n.left]

theorem make {m L : ℕ} (b : Band) (short : b.b ≤ (3/2)*b.a)
    (pos : 0 < m) (dyadic : ∃ k : ℕ, L = 2^k)
    (lo : m ≤ L) (hi : L ≤ 2*m) :
    ∃ t : Wing, t.Narrow ∧ t.m = m ∧ t.L = L ∧ t.high = b := by
  let f := b.scale (L:ℝ)⁻¹
  have q : 0 < (L:ℝ) := by exact_mod_cast pos.trans_le lo
  have p := inv_pos.mpr q
  have s : f.b ≤ (3/2)*f.a := by
    rw [Band.a_scale _ p,Band.b_scale _ p]
    (set_option backward.isDefEq.respectTransparency false in
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
     have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have qq7 := fun (qq1 : ¬(Nat.cast L)⁻¹ * b.b ≤ 3 / 2 * ((Nat.cast L)⁻¹ * b.a)) => have qq4 : (0 : ℝ) < ((Nat.cast L)⁻¹) := (p :); have qq5 : ((3 / 2 * ((Nat.cast L)⁻¹ * b.a)) : ℝ) < ((Nat.cast L)⁻¹ * b.b) := ((not_le.mp qq1) :);
       (lt_irrefl _ (by linear_combination (2 / 3) * (mul_nonneg (le_of_lt (sub_pos.mpr qq4)) (sub_nonneg.mpr short)) + (2 / 3) * qq5 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction qq7)
  refine ⟨⟨f,m,L,f.a,⟨pos,dyadic,lo,hi,f.pos⟩,
    by constructor <;> (first
                        | (set_option backward.isDefEq.respectTransparency false in
                           have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                           have qq6 := fun (qq1 : ¬f.a / 2 ≤ f.a) => have qq3 : (0 : ℝ) < ((Band.scale b (Nat.cast L)⁻¹).a) := ((Band.pos (Band.scale b (Nat.cast L)⁻¹)) :);
                             have qq4 : (((Band.scale b (Nat.cast L)⁻¹).a) : ℝ) < (f.a / 2) := ((not_le.mp qq1) :); (lt_irrefl _ (by linear_combination qq3 + 2 * qq4 : (0 : ℝ) < 0) :)
                           exact Classical.byContradiction qq6)
                        | (set_option backward.isDefEq.respectTransparency false in
                           have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                           have qq5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                           have qq8 := fun (qq1 : ¬f.b ≤ 2 * f.a) => have qq3 : (0 : ℝ) < ((Band.scale b (Nat.cast L)⁻¹).a) := ((Band.pos (Band.scale b (Nat.cast L)⁻¹)) :);
                             have qq4 : ((2 * f.a) : ℝ) < ((Band.scale b (Nat.cast L)⁻¹).b) := ((not_le.mp qq1) :); have qq6 : (((Band.scale b (Nat.cast L)⁻¹).b) : ℝ) ≤ (3 / 2 * f.a) := (s :);
                             (lt_irrefl _ (by linear_combination qq3 + 2 * qq4 + 2 * qq6 : (0 : ℝ) < 0) :)
                           exact Classical.byContradiction qq8)
                        | (set_option backward.isDefEq.respectTransparency false in
                           have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 15)
                           have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                           have qq6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                           have qq7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                           have qq10 := fun (qq1 : ¬f.b ≤ 17 / 10 * f.a) => have qq4 : (0 : ℝ) < ((Band.scale b (Nat.cast L)⁻¹).a) := ((Band.pos (Band.scale b (Nat.cast L)⁻¹)) :);
                             have qq5 : ((17 / 10 * f.a) : ℝ) < ((Band.scale b (Nat.cast L)⁻¹).b) := ((not_le.mp qq1) :); have qq8 : (((Band.scale b (Nat.cast L)⁻¹).b) : ℝ) ≤ (3 / 2 * f.a) := (s :);
                             (lt_irrefl _ (by linear_combination qq4 + 5 * qq5 + 5 * qq8 : (0 : ℝ) < 0) :)
                           exact Classical.byContradiction qq10))⟩,⟨rfl,s⟩,rfl,rfl,?_⟩
  change f.scale L = b
  rw [←Band.scale_mul _ q p,mul_inv_cancel₀ q.ne', Band.scale_one]

theorem recover_e {w d : ℝ} {x : Batch P K} (h : t.deficit w x ≤ d) :
    dimℚ K * (w - rdLog K / 2) - t.m * t.high.ell - dimℚ K * t.L * d ≤ x.e := by
  have e : dimℚ K * t.L * t.deficit w x =
      dimℚ K * (w-rdLog K/2) - t.m*t.high.ell - x.e := by
    have l : 0 < (t.L:ℝ) := by (set_option backward.isDefEq.respectTransparency false in
                                let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                have q4 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                                have q5 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q5
                                have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast t.m)) q6 (@Cash.Proof.ajs ℝ _ _ _)
                                have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (And.left (mL t))
                                have q9 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q10 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q11 := Cash.Proof.both _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                have q12 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q13 := Cash.Proof.both _ _ _ _ _ _ _ q5 q12 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                have q14 := Cash.L.negD _ _ 6 q13 (Cash.L.negD _ _ 5 q11 (Cash.L.packD _ _ q8))
                                have q16 := fun (q2 : Cash.L.D (K := ℝ) (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (Cash.Proof.pre (Nat.cast t.m) (nat_lit 1) Cash.Proof.eps)) (nat_lit 6)) =>
                                  Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
                                  (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q2 q4 q14 (@Cash.L.topD ℝ _ _) rfl
                                have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                  (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q3 t.L)
                                have q18 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast t.L) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q19 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast t.L) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast t.L)) q19
                                have q21 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast t.L) 1 Cash.Proof.eps))
                                have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q20 q21
                                have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast t.L)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q3
                                  (Nat.cast t.m)) q10) (@Cash.Proof.ajs ℝ _ _ _)) (Lm t)
                                have q26 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q12 q19 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (Cash.L.packD _ _ q25)
                                have q27 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps))
                                have q28 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t.L) 1 Cash.Proof.eps))
                                have q29 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps))
                                have q30 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t.L) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q31 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                have q32 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t.L) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q33 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q34 := Cash.Proof.both _ _ _ _ _ _ _ q32 q33 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                have q35 := @Cash.L.topD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t.L) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                  (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps)))
                                have q37 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast t.L))) => have q23 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 (Cash.Proof.negLT _ _ _ q1) :); have q24 := (Cash.L.intersect _ 5 6
                                  (Cash.L.packD _ _ q17) (Cash.L.negD _ _ 5 q18 (Cash.L.packD _ _ q23)) :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ q27 q28 (Cash.Proof.left1 _ _ _ _ _ q18 q29) (Cash.Proof.left0 _ _ _ _ _ q30 q31) _ _ 6 7
                                                                                                               (Cash.L.refute _ _ q16) q24 q26 (Cash.L.negD _ _ _ q34 q35) (@Eq.refl Bool true) :)
                                exact Classical.byContradiction q37)
    have b : 0 < dimℚ K := by (set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1 qi2
                               have q2 := @NumberField.to_charZero _ _ qi2
                               let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                               have q4 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                                 (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q3 (finrank ℚ K))
                               have q5 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast (finrank ℚ K)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q6 := @Cash.Proof.normAtom ℝ q3 (Nat.cast (finrank ℚ K))
                               have q7 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast (finrank ℚ K)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q8 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast (finrank ℚ K)) 1 Cash.Proof.eps))
                               have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q6 q7) q8
                               have q12 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                               have q13 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q13
                               have q15 := Cash.Proof.normSub _ _ _ _ _ q6 q14 (@Cash.Proof.ajs ℝ _ _ _)
                               have q16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 (@deg_one _ _ qi2)
                               have q17 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q18 := Cash.Proof.both _ _ _ _ _ _ _ q17 q7 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                               have q19 := Cash.Proof.both _ _ _ _ _ _ _ q13 q5 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                               have q20 := Cash.L.negD _ _ 6 q19 (Cash.L.negD _ _ 5 q18 (Cash.L.packD _ _ q16))
                               have q22 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast (finrank ℚ K)))) => have q10 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 (Cash.Proof.negLT _ _ _ q1) :); have q11 := (Cash.L.intersect _ 5 6
                                 (Cash.L.packD _ _ q4) (Cash.L.negD _ _ 5 q5 (Cash.L.packD _ _ q10)) :);
                                 (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
                                    (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q11 q12 q20 (@Cash.L.topD ℝ _ _) rfl :)
                               exact Classical.byContradiction q22)
    rw [deficit,fuel,Wing.e,high_ell]
    field_simp
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q2 := @NumberField.to_charZero _ _ qi4
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q9 := fun (q1 : ¬Nat.cast (finrank ℚ K) * (w - rdLog K / 2) - Nat.cast t.m * Band.ell (high t) - Nat.cast (finrank ℚ K) * Nat.cast t.L * d ≤ Batch.e x) => have q4 : (1 : ℝ) ≤ (Nat.cast (finrank ℚ K)) := ((@deg_one _ _ qi4) :);
     have q5 : ((Nat.cast t.m) : ℝ) ≤ (Nat.cast t.L) := ((And.left (And.right (mL t))) :); have q6 : (1 : ℝ) ≤ (Nat.cast t.m) := ((And.left (mL t)) :);
     have q7 : ((Batch.e x) : ℝ) < (Nat.cast (finrank ℚ K) * (w - rdLog K / 2) - Nat.cast t.m * Band.ell (high t) - Nat.cast (finrank ℚ K) * Nat.cast t.L * d) := ((not_le.mp q1) :);
     (lt_irrefl _ (by linear_combination (mul_nonneg (le_of_lt (mul_pos (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (sub_nonneg.mpr q4)) (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (add_nonneg (sub_nonneg.mpr q5)
                        (sub_nonneg.mpr q6))))) (sub_nonneg.mpr h)) + (-(1)) * e + q7 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q9)

end Wing

variable [Spectrum.WAPI] [IsGalois ℚ K] [Laws P] [Harvest P] {ι : K →+* F}

theorem Kite.sink {k : Kite} {C d w ε : ℝ} (reach : LP.Reach (k.region P ι) C d)
    (big : 4 * HR.rad K / exp w ≤ ε) (small : ε ≤ 1) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, ∃ x : Batch P K, (k.wing u).Fly ι w x ∧
      (k.wing u).cost x ≤ C ∧ (k.wing u).deficit w x ≤ d + 2*ε := by
  have p : 0 < ε := by (set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1 qi2 _ _ _ _
                        let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                        have q3 := @Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
                        let q6 := Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps
                        let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                        have q8 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q9 := Cash.Proof.left0 _ _ _ _ _ q8 (@Cash.Proof.azl ℝ q2 q7)
                        have q10 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl)
                        have q11 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q12 := @Cash.Proof.cLeaf ℝ q2 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q13 := Cash.Proof.both _ _ _ _ _ _ _ q11 q12 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                        have q14 := @Cash.Proof.cLeaf ℝ q2 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q15 := Cash.Proof.both _ _ _ _ _ _ _ q8 q14 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                        have q16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q7 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q11) (@Cash.Proof.ajs ℝ _ q7 _))
                          (@HR.one_le_rad _ _ qi2)
                        have q17 := Cash.L.negD _ _ 6 q13 (Cash.L.negD _ _ 5 q15 (Cash.L.packD _ _ q16))
                        have q19 := fun (q5 : Cash.L.D q7 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q7) (@Cash.L.linkOne ℝ q2 Cash.L.Rules.realLaw) q9 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q5 q10 q17
                          (@Cash.L.topD ℝ _ _) rfl
                        have q21 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 (rexp w)))
                        have q27 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (rexp w) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp w)) q27
                        have q29 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp w) 1 Cash.Proof.eps))
                        have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q28 q29
                        have q32 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                        have q33 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp w) 1 Cash.Proof.eps))
                        have q34 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp w)) q32 q33
                        have q35 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q34 (And.left (Cash.L.Rules.exp w))
                        have q37 := fun (q26 : rexp w ≤ 0) => have q31 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q30 q26 :); have q36 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q31) (Cash.L.negD _ _ 1 q27 (Cash.L.packD _ _ q35)) :);
                          (Cash.L.botD _ q36 :)
                        have q38 := fun (q20 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp w)⁻¹ 1 Cash.Proof.eps)) 6) => have q25 := (fun (q22 : 0 < (rexp w)⁻¹) => have q23 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                          (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q22 :);
                          have q24 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q23) q20 :); (Cash.L.botD _ q24 :) :); (Or.elim (And.left q21) q25 q37 :)
                        have q40 := fun (q4 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 (Cash.Proof.pre (rexp w)⁻¹ 1 Cash.Proof.eps))) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                          (@Cash.Proof.preL ℝ _ _ _ _ _ 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q19) (Cash.L.refute _ _ q38) q4 rfl
                        have q41 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (HR.rad K) 1 (Cash.Proof.pre (rexp w)⁻¹ 1 Cash.Proof.eps))
                        have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q41 (@Eq.refl Bool true)
                        have q43 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨4, 0, 0⟩) rfl) q42 (Cash.L.refute _ _ q40)
                        have q44 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre ε 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q45 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre ε 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q46 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 ε) q45
                        have q47 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
                        have q48 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q46 q47
                        have q50 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                        have q51 := @Cash.Rules.div_rule ℝ q2 (4 * HR.rad K) (rexp w)
                        have q52 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q6) rfl
                        have q53 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 4) (@Cash.Proof.normAtom ℝ q2 (HR.rad K)) q52
                        have q54 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (rexp w)⁻¹ 1 Cash.Proof.eps)
                        have q55 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (Cash.Proof.preL (HR.rad K) _ _ _ 1 q54) rfl
                        have q56 := Cash.Proof.normMul _ _ _ _ _ q53 (@Cash.Proof.normAtom ℝ q2 ((rexp w)⁻¹)) q55
                        have q57 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (HR.rad K) 1 (Cash.Proof.pre (rexp w)⁻¹ 1 Cash.Proof.eps)) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                        have q58 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 ε) (Cash.Proof.normNeg _ _ _ (Eq.trans q51 q56) q57) (@Cash.Proof.ajs ℝ _ _ _)
                        have q59 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q58 big
                        have q60 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (HR.rad K) 1 (Cash.Proof.pre (rexp w)⁻¹ 1 Cash.Proof.eps)) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                        have q61 := Cash.Proof.both _ _ _ _ _ _ _ q60 q45 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                        have q62 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre ε 1 Cash.Proof.eps)
                        have q63 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) q62 rfl
                        have q64 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) q41 rfl
                        have q65 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 (Cash.Proof.pre (rexp w)⁻¹ 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 3⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
                        have q66 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q64 q63 q65) (Cash.L.negD _ _ 5 q61 (Cash.L.packD _ _ q59))
                        have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) q62 rfl
                        have q68 := Cash.Proof.mulL _ _ _ _ _ _ q42 q67 (@Cash.Proof.aj ℝ _ _ _)
                        have q69 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨4, 0, 0⟩) rfl) q68 q66
                        have q70 := @Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 (Cash.Proof.pre (rexp w)⁻¹ 1 Cash.Proof.eps)))
                        have q71 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 (Cash.Proof.pre (rexp w)⁻¹ 1 Cash.Proof.eps)))
                        have q72 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q73 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 (Cash.Proof.pre (rexp w)⁻¹ 1 Cash.Proof.eps)))) 1 Cash.Proof.eps))
                        have q74 := @Cash.L.topD ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 (Cash.Proof.pre
                          (rexp w)⁻¹ 1 Cash.Proof.eps)))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))) 1 Cash.Proof.eps)))
                        have q76 := fun (q1 : ¬0 < ε) => have q49 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q48 (Cash.Proof.negLT _ _ _ q1) :);
                          (Cash.L.OrderBox.conflict _ _ _ _ _ _ q70 q3 (Cash.Proof.left1 _ _ _ _ _ q44 q71) (Cash.Proof.left1 _ _ _ _ _ q72 q73) _ 6 _ _ q43 (Cash.L.negD _ _ 5 q44 (Cash.L.packD _ _ q49)) q69 q74 (@Eq.refl Bool true) :)
                        exact Classical.byContradiction q76)
  have h : ∀ᶠ v in atTop, 3 * exp (w-v) ≤ ε := by
    filter_upwards [eventually_small (3 * exp w) p] with v hv using (by (set_option backward.isDefEq.respectTransparency false in
                                                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                                         let q3 := rexp (w - v)
                                                                         let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                         let q6 := Cash.Proof.pre ε 1 Cash.Proof.eps
                                                                         let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                                                         let q8 := Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps
                                                                         let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                                                         let q10 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                                         let q11 := Cash.Proof.leaf ⟨3, 0, 0⟩ q10
                                                                         let q12 := Cash.Proof.pre (Cash.L.Lg q11) 1 Cash.Proof.eps
                                                                         let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                                                                         have q14 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q15 := @Cash.Proof.left1 ℝ _ q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6) q7 Cash.Proof.z q11 q14 (@Cash.Proof.azr ℝ q5 q11)
                                                                         let q18 := Cash.Proof.pre (rexp w) 1 (Cash.Proof.pre (rexp (-v)) 1 Cash.Proof.eps)
                                                                         let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ q18
                                                                         have q20 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (rexp (-v)) 1 Cash.Proof.eps)
                                                                         have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (rexp w) _ _ _ 1 q20) rfl
                                                                         have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                         let q23 := Cash.Proof.pre (rexp w) 1 Cash.Proof.eps
                                                                         have q24 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q23)
                                                                         have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp w)) q22 q24
                                                                         have q26 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 (And.left (Cash.L.Rules.exp w))
                                                                         have q27 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q22 (@Cash.Proof.azr ℝ _ _)) (And.left
                                                                           (Cash.L.Rules.exp (-v)))
                                                                         have q29 := fun (q17 : Cash.L.D q19 6) => Cash.L.Product.conflict _ _ _ q21 1 1 _ (Cash.L.packD _ _ q26) (Cash.L.packD _ _ q27) q17 rfl
                                                                         have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q18) (@Eq.refl Bool true)
                                                                         have q31 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) q30 (Cash.L.refute _ _ q29)
                                                                         have q32 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q23) rfl
                                                                         have q33 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 3) (@Cash.Proof.normAtom ℝ q5 (rexp w)) q32
                                                                         have q34 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (Cash.Proof.preL (rexp w) _ _ _ 1 q20) rfl
                                                                         let q35 := Cash.Proof.leaf ⟨3, 0, 0⟩ q18
                                                                         have q36 := @Cash.Proof.normMul ℝ _ (3 * rexp w) (rexp (-v)) (Cash.Proof.leaf ⟨3, 0, 0⟩ q23) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp
                                                                           (-v)) 1 Cash.Proof.eps)) q35 q33 (@Cash.Proof.normAtom ℝ q5 (rexp (-v))) q34
                                                                         have q37 := @Cash.Proof.cLeaf ℝ q5 q18 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                                                                         have q38 := @Cash.Proof.normNeg ℝ _ (3 * rexp w * rexp (-v)) q35 (Cash.Proof.leaf ⟨0, 3, 0⟩ q18) q36 q37
                                                                         have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 ε) q38 (@Cash.Proof.ajs ℝ _ q7 _)
                                                                         have q40 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q39 hv
                                                                         have q41 := @Cash.Proof.cLeaf ℝ q5 q18 (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                         have q42 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q43 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 3, 0⟩ q18) q7 q35 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6) Cash.Proof.z Cash.Proof.z Cash.Proof.z q41 q42
                                                                           (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                         have q44 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q18) rfl
                                                                         have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                                                                         have q46 := @Cash.Proof.aj ℝ q5 q19 (Cash.Proof.leaf ⟨0, 1, 2⟩ q6)
                                                                         have q47 := @Cash.Proof.mulL ℝ _ q35 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6) (Cash.Proof.leaf ⟨1, 0, 2⟩ Cash.Proof.eps) q19 (Cash.Proof.leaf ⟨0, 1, 2⟩ q6) (Cash.Proof.node q19
                                                                           (Cash.Proof.leaf ⟨0, 1, 2⟩ q6)) q44 q45 q46
                                                                         have q48 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 2⟩) rfl) q47 (Cash.L.negD _ _ 5 q43 (Cash.L.packD _ _ q40))
                                                                         have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 2⟩) (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                                                                         have q50 := @Cash.Proof.aj ℝ q5 q35 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                                                                         have q51 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q30 q49 q50) q48
                                                                         have q52 := @Cash.Proof.left1 ℝ _ q35 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6) q7 Cash.Proof.z q35 q14 (@Cash.Proof.azr ℝ q5 q35)
                                                                         have q53 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         let q54 := Cash.Proof.pre (Cash.L.Lg q35) 1 Cash.Proof.eps
                                                                         let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ q54
                                                                         have q56 := Cash.Proof.left1 _ _ _ _ _ q53 (@Cash.Proof.azr ℝ q5 q55)
                                                                         let q57 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                                                         let q58 := Cash.Proof.node q55 q57
                                                                         have q60 := fun (q16 : Cash.L.D q7 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q35)
                                                                           (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7) q52 q56 _ _ _ _ q31 q16 q51 (@Cash.L.topD ℝ q5 q58) (@Eq.refl Bool true)
                                                                         have q61 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 ε) q42
                                                                         have q62 := @Cash.Proof.aj ℝ q5 q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                                                                         have q63 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q10) rfl
                                                                         have q64 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 3) (@Cash.Proof.normAtom ℝ q5 q3) q63
                                                                         have q66 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q10) rfl
                                                                         have q67 := Cash.Proof.mulL _ _ _ _ _ _ q66 q45 (@Cash.Proof.aj ℝ _ _ _)
                                                                         have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q10) rfl
                                                                         let q71 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                                                         have q72 := Cash.Proof.left0 _ _ _ _ _ q53 (@Cash.Proof.azl ℝ q5 q71)
                                                                         have q73 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) q69 (@Cash.L.topD ℝ _ _)
                                                                         have q74 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q75 := @Cash.Proof.cLeaf ℝ q5 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q76 := Cash.Proof.both _ _ _ _ _ _ _ q74 q75 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                         let q81 := Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps
                                                                         have q82 := @Cash.Proof.cLeaf ℝ q5 q81 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q83 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log (rexp w))) q82
                                                                         let q84 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)
                                                                         let q85 := Cash.Proof.leaf ⟨0, 1, 0⟩ q81
                                                                         have q86 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 w) q83 (@Cash.Proof.aj ℝ q5 q84 q85)
                                                                         have q87 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q86 (And.right (Cash.L.Rules.exp w))
                                                                         have q88 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre w 1 Cash.Proof.eps)
                                                                         have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q88 rfl
                                                                         have q90 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q81) rfl
                                                                         have q91 := Cash.Proof.mulL _ _ _ _ _ _ q89 q90 (@Cash.Proof.aj ℝ _ _ _)
                                                                         have q92 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q87)) q91
                                                                         have q93 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre v 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q94 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 v) q93
                                                                         let q95 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre v 1 Cash.Proof.eps)
                                                                         have q96 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 w) q94 (@Cash.Proof.aj ℝ q5 q84 q95)
                                                                         let q97 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
                                                                         have q98 := @Cash.Proof.cLeaf ℝ q5 q97 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q99 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log q3)) q98
                                                                         let q100 := Cash.Proof.leaf ⟨0, 1, 0⟩ q97
                                                                         let q101 := Cash.Proof.node q95 q100
                                                                         have q102 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q95 q100) (@Cash.Proof.aj ℝ q5 q84 q101)
                                                                         have q103 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q96 q99 q102) (And.right (Cash.L.Rules.exp (w - v)))
                                                                         let q105 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ q23)) 1 Cash.Proof.eps
                                                                         let q106 := Cash.Proof.leaf ⟨0, 1, 0⟩ q105
                                                                         let q107 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q106)
                                                                           (Cash.Proof.leaf ⟨1, 0, 0⟩ q81)
                                                                         have q108 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)
                                                                         have q109 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨3, 0, 0⟩ q23)
                                                                         have q110 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp w)) (@Cash.Proof.normAtom ℝ q5 (log (rexp w)))
                                                                         have q111 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                                           ⟨1, 0, 0⟩ q81)
                                                                         have q112 := @Cash.Proof.cLeaf ℝ q5 q81 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q113 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         let q114 := Cash.Proof.leaf ⟨1, 0, 0⟩ q105
                                                                         have q115 := Cash.Proof.left0 _ _ _ _ _ q113 (@Cash.Proof.azl ℝ q5 q114)
                                                                         have q116 := Cash.Proof.both _ _ _ _ _ _ _ q115 q112 (@Cash.Proof.azr ℝ q5 q114)
                                                                         have q117 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q108 q110 q109 q32 q111 q116
                                                                         have q118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q23) rfl
                                                                         have q119 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) q118 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q26))
                                                                         have q120 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q121 := @Cash.Proof.cLeaf ℝ q5 q105 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q122 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q106
                                                                           (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                           ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q114 Cash.Proof.z Cash.Proof.z Cash.Proof.z q120 q121 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                         have q123 := Cash.Proof.both _ _ _ _ _ _ _ q122 q82 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                         have q125 := fun (q104 : Cash.L.D q107 3) => Cash.L.orClash _ _ _ _ q117 q119 (Cash.L.negD _ _ _ q123 q104)
                                                                         have q126 := @Cash.L.unpackD ℝ q5 q107 Cash.Proof.Kind.eq (Cash.L.refute _ _ q125)
                                                                         have q127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q81) rfl
                                                                         have q128 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                         have q129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q128 rfl
                                                                         have q130 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q105) (@Eq.refl Bool true)
                                                                         have q131 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q114
                                                                         have q132 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                           ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q114) q85
                                                                         have q133 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q129 q130 q131) q127 q132
                                                                         have q136 := fun (q134 : Cash.L.D q58 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q35)
                                                                           (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7) q52 q56 _ _ _ _ q31 (@Cash.L.topD ℝ q5 q7) q51 q134 rfl
                                                                         have q137 := @Cash.Proof.cLeaf ℝ q5 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q138 := Cash.Proof.both _ _ _ _ _ _ _ q137 q53 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                         let q139 := Cash.Proof.leaf ⟨0, 1, 0⟩ q54
                                                                         have q140 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q139 q9) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q138 (Cash.L.refute _ _ q136))
                                                                         let q141 := Cash.Proof.node q114 q9
                                                                         have q142 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q141
                                                                         have q143 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q114 q9) q142
                                                                         let q144 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q141
                                                                         have q145 := Cash.Proof.right1 _ _ _ _ _ q143 (@Cash.Proof.aj ℝ q5 q139 q144)
                                                                         let q146 := Cash.Proof.node q139 q144
                                                                         have q147 := Cash.Proof.left0 _ _ _ _ _ q145 (@Cash.Proof.aj ℝ q5 q146 q85)
                                                                         have q148 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q126 q133) q140 q147
                                                                         have q149 := @Cash.Proof.ajs ℝ q5 q84 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                         let q150 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q84
                                                                         have q151 := Cash.Proof.right0 _ _ _ _ _ q149 (@Cash.Proof.aj ℝ q5 q150 q141)
                                                                         let q152 := Cash.Proof.node q150 q141
                                                                         have q153 := Cash.Proof.right1 _ _ _ _ _ q151 (@Cash.Proof.aj ℝ q5 q139 q152)
                                                                         have q154 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q139 q152) (Cash.Proof.node q85 q101)
                                                                         have q155 := Cash.Proof.both _ _ _ _ _ _ _ q153 (@Cash.Proof.ajs ℝ q5 q101 q85) q154
                                                                         have q156 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q103)) q148 q155
                                                                         have q157 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre w 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q158 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                         have q159 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q157 q158) q142
                                                                         have q160 := Cash.Proof.right1 _ _ _ _ _ q159 (@Cash.Proof.aj ℝ q5 q139 q144)
                                                                         have q161 := @Cash.Proof.right0 ℝ _ q85 q101 (Cash.Proof.leaf ⟨1, 0, 0⟩ q81) Cash.Proof.z q101 q82 (@Cash.Proof.azl ℝ q5 q101)
                                                                         have q162 := Cash.Proof.both _ _ _ _ _ _ _ q160 q161 (@Cash.Proof.aj ℝ q5 q146 q101)
                                                                         have q163 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q92 q156 q162
                                                                         let q165 := Cash.Proof.pre (log (rexp (-v))) 1 Cash.Proof.eps
                                                                         let q166 := Cash.Proof.leaf ⟨0, 1, 0⟩ q165
                                                                         let q167 := Cash.Proof.node (Cash.Proof.node q55 q106) q166
                                                                         have q168 := @Cash.L.weaken ℝ _ q19 1 3 rfl (Cash.L.refute _ _ q29)
                                                                         have q169 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) q30 q168
                                                                         have q171 := fun (q164 : Cash.L.D q167 3) => Cash.L.orClash _ _ _ _ (@Cash.L.prodLinked ℝ _ _ _ _ q35 q114 _ q55 _ q167 q109 (@Cash.L.linkGiven ℝ _ _ _ _ _
                                                                           (@Cash.Proof.normAtom ℝ q5 (rexp (-v))) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q35) q34 (@Cash.Proof.aj ℝ _ q114 _)
                                                                           (@Cash.Proof.both ℝ _ _ q166 q114 _ q55 _ q55 (@Cash.Proof.left1 ℝ _ q55 q106 q114 _ q55 q121 (@Cash.Proof.azr ℝ q5 q55)) (@Cash.Proof.cLeaf ℝ _ q165 _ _
                                                                           (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ q5 q55))) q169 q164
                                                                         have q172 := @Cash.L.unpackD ℝ q5 q167 Cash.Proof.Kind.eq (Cash.L.refute _ _ q171)
                                                                         have q173 := @Cash.Proof.cLeaf ℝ q5 q165 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q174 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log (rexp (-v)))) q173
                                                                         have q175 := Cash.Proof.normSub _ _ _ _ _ q94 q174 (@Cash.Proof.ajs ℝ q5 q95 q166)
                                                                         have q176 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q175 (And.right (Cash.L.Rules.exp (-v)))
                                                                         have q177 := @Cash.Proof.cLeaf ℝ q5 q165 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q178 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre v 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q179 := Cash.Proof.both _ _ _ _ _ _ _ q177 q178 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                         have q180 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q165) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre v 1 Cash.Proof.eps))) Cash.Proof.Kind.eq
                                                                           (Cash.L.negD _ _ 4 q179 (Cash.L.packD _ _ q176))
                                                                         let q182 := Cash.Proof.leaf ⟨1, 0, 0⟩ q97
                                                                         let q183 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                           (Cash.Proof.node q182 q13)
                                                                         have q184 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ q5 (log q3))
                                                                         have q185 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q182
                                                                         have q186 := @Cash.Proof.cLeaf ℝ q5 q97 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q187 := Cash.Proof.left0 _ _ _ _ _ q186 (@Cash.Proof.azl ℝ q5 q71)
                                                                         have q188 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                           (Cash.Proof.node q100 q71) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                           ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q182 Cash.Proof.z q71 q71 q113 q187 (@Cash.Proof.azl ℝ q5 q71)
                                                                         have q189 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q108 q184 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q11) q63 q185 q188
                                                                         have q190 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q22 (@Cash.Proof.azr ℝ _ _)) (And.left
                                                                           (Cash.L.Rules.exp (w - v)))
                                                                         have q191 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) q69 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q190))
                                                                         have q193 := fun (q181 : Cash.L.D q183 3) => Cash.L.orClash _ _ _ _ q189 q191 (@Cash.L.negD ℝ _ q183 _ 3 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q120
                                                                           (@Cash.Proof.both ℝ _ q182 q13 q100 q71 _ _ _ q98 q75 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) q181)
                                                                         have q194 := @Cash.L.unpackD ℝ q5 q183 Cash.Proof.Kind.eq (Cash.L.refute _ _ q193)
                                                                         have q195 := Cash.Proof.hadd _ _ _ _ _ q180 q194 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                                           (@Cash.Proof.aj ℝ _ _ _))
                                                                         have q196 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q172 q195 (@Cash.Proof.both ℝ _ _ q166 _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q55 q106 _ _ _
                                                                           (@Cash.Proof.ajs ℝ _ q106 _) (@Cash.Proof.aj ℝ _ q55 _)) (@Cash.Proof.right0 ℝ _ _ _ q166 _ _ q177 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                         have q197 := @Cash.Proof.cLeaf ℝ q5 q54 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q198 := @Cash.Proof.cLeaf ℝ q5 q105 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q199 := @Cash.Proof.left0 ℝ _ q114 q9 q106 Cash.Proof.z q9 q198 (@Cash.Proof.azl ℝ q5 q9)
                                                                         have q200 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q141
                                                                           (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q106 Cash.Proof.z q9 q9 q113 q199
                                                                           (@Cash.Proof.azl ℝ q5 q9)
                                                                         have q201 := Cash.Proof.both _ _ _ _ _ _ _ q197 q200 (@Cash.Proof.azl ℝ q5 q9)
                                                                         have q202 := Cash.Proof.both _ _ _ _ _ _ _ q201 (@Cash.Proof.both ℝ _ q95 q100 _ _ _ q13 q13 q178 (@Cash.Proof.right0 ℝ _ q182 q13 q100 _ q13 q186
                                                                           (@Cash.Proof.azl ℝ _ q13)) (@Cash.Proof.azl ℝ _ q13)) (@Cash.Proof.aj ℝ q5 q9 q13)
                                                                         have q203 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q163 q196 q202
                                                                         have q204 := @Cash.Proof.cLeaf ℝ q5 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q205 := Cash.Proof.both _ _ _ _ _ _ _ q53 q204 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                         have q207 := fun (q1 : ¬3 * q3 ≤ ε) => have q65 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q64 q61 q62)
                                                                           (Cash.Proof.negLE _ _ _ q1) :); have q68 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 2⟩) rfl) q67 (Cash.L.packD _ _ q65) :);
                                                                           have q70 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q69 q49 q62) q68 :); have q79 := (fun (q4 : Cash.L.D
                                                                           (Cash.Proof.node q9 q13) 5) => have q77 := (@Cash.L.negD ℝ _ (Cash.Proof.node q9 q13) (Cash.Proof.node q57 q71) 5 q76 q4 :); (Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                                           (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q11) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7) q15 q72 _ _ _ 6 q73 (Cash.L.refute _ _ q60) q70 q77
                                                                           (@Eq.refl Bool true) :) :); have q80 := (@Cash.L.unpackD ℝ q5 (Cash.Proof.node q57 q71) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q76 (Cash.L.refute _ _ q79)) :);
                                                                           have q206 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q80 q203 q205 :); (Cash.Proof.hfalse q206 :)
                                                                         exact Classical.byContradiction q207))
  unfold LP.Reach at reach
  obtain ⟨v,⟨u,hu,l,⟨x,f,rfl⟩,c,e⟩,b,g⟩ :=
    (reach.and_eventually (h.and (eventually_ge_atTop w))).exists
  obtain ⟨y,r,j,de⟩ := f.descend g (by (set_option backward.isDefEq.respectTransparency false in
                                        rename_i qi1 qi2 _ _ _ _
                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                        let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                        let q5 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps)
                                        let q6 := Cash.Proof.pre (Cash.L.Lg q5) 1 Cash.Proof.eps
                                        let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                        have q8 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q9 := Cash.Proof.left0 _ _ _ _ _ q8 (@Cash.Proof.azl ℝ q4 q5)
                                        let q12 := Cash.Proof.pre (rexp w)⁻¹ 1 Cash.Proof.eps
                                        let q14 := Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps
                                        let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                                        have q16 := Cash.Proof.left0 _ _ _ _ _ q8 (@Cash.Proof.azl ℝ q4 q15)
                                        have q17 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
                                        have q18 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q19 := @Cash.Proof.cLeaf ℝ q4 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q20 := Cash.Proof.both _ _ _ _ _ _ _ q18 q19 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q21 := @Cash.Proof.cLeaf ℝ q4 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q22 := Cash.Proof.both _ _ _ _ _ _ _ q8 q21 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q15 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q18)
                                          (@Cash.Proof.ajs ℝ _ q15 _)) (@HR.one_le_rad _ _ qi2)
                                        have q24 := Cash.L.negD _ _ 6 q20 (Cash.L.negD _ _ 5 q22 (Cash.L.packD _ _ q23))
                                        have q26 := fun (q13 : Cash.L.D q15 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q15) (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q16
                                          (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q13 q17 q24 (@Cash.L.topD ℝ _ _) rfl
                                        have q28 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 (rexp w)))
                                        let q34 := Cash.Proof.pre (rexp w) 1 Cash.Proof.eps
                                        have q35 := @Cash.Proof.cLeaf ℝ q4 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q36 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp w)) q35
                                        have q37 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q34)
                                        have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q36 q37
                                        have q40 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q41 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q34)
                                        have q42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp w)) q40 q41
                                        have q43 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q42 (And.left (Cash.L.Rules.exp w))
                                        have q45 := fun (q33 : rexp w ≤ 0) => have q39 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q38 q33 :); have q44 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q39) (Cash.L.negD _ _ 1 q35
                                          (Cash.L.packD _ _ q43)) :); (Cash.L.botD _ q44 :)
                                        have q46 := fun (q27 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) 6) => have q32 := (fun (q29 : 0 < (rexp w)⁻¹) => have q30 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                                          (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q29 :);
                                          have q31 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q30) q27 :); (Cash.L.botD _ q31 :) :); (Or.elim (And.left q28) q32 q45 :)
                                        have q48 := fun (q11 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q12)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ q12 _ _ _ _
                                          (@Cash.Proof.preL ℝ _ _ _ q12 q12 1 (@Cash.Proof.epsL ℝ _ q12)) rfl) _ _ _ (Cash.L.refute _ _ q26) (Cash.L.refute _ _ q46) q11 rfl
                                        have q49 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (HR.rad K) 1 q12)
                                        have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q49 (@Eq.refl Bool true)
                                        have q51 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q50 (Cash.L.refute _ _ q48)
                                        have q52 := @Cash.Rules.div_rule ℝ q4 (4 * HR.rad K) (rexp w)
                                        have q53 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q14) rfl
                                        have q54 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 4) (@Cash.Proof.normAtom ℝ q4 (HR.rad K)) q53
                                        have q55 := Cash.Proof.preL (HR.rad K) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q12)
                                        have q56 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q55 rfl
                                        have q57 := Cash.Proof.normMul _ _ _ _ _ q54 (@Cash.Proof.normAtom ℝ q4 ((rexp w)⁻¹)) q56
                                        have q58 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (HR.rad K) 1 q12) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                        have q59 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 ε) (Cash.Proof.normNeg _ _ _ (Eq.trans q52 q57) q58) (@Cash.Proof.ajs ℝ _ q5 _)
                                        have q60 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q59 big
                                        have q61 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre ε 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q62 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (HR.rad K) 1 q12) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                        have q63 := Cash.Proof.both _ _ _ _ _ _ _ q62 q61 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q64 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre ε 1 Cash.Proof.eps)
                                        have q65 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) q64 rfl
                                        have q66 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) q49 rfl
                                        have q67 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q12)) (Cash.Proof.leaf ⟨0, 1, 3⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
                                        have q68 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q66 q65 q67) (Cash.L.negD _ _ 5 q63 (Cash.L.packD _ _ q60))
                                        have q69 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre ε 1 Cash.Proof.eps) (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
                                        have q70 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (HR.rad K) 1 q12) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q71 := Cash.Proof.both _ _ _ _ _ _ _ q70 q69 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) q64 rfl
                                        have q73 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) q49 rfl
                                        have q74 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q12)) q5
                                        have q75 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q73 q72 q74) (Cash.L.negD _ _ _ q71 q68)
                                        have q76 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q12))
                                        have q77 := Cash.Proof.left0 _ _ _ _ _ q62 (@Cash.Proof.azl ℝ q4 q5)
                                        have q78 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q12))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q79 := Cash.Proof.left1 _ _ _ _ _ q78 (@Cash.Proof.azr ℝ q4 q7)
                                        let q80 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q12))) 1 Cash.Proof.eps)
                                        let q81 := Cash.Proof.node q7 q80
                                        have q83 := fun (q10 : Cash.L.D q5 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q5) q76 q77 q79 _ _ _ _ q10 q51 q75 (@Cash.L.topD ℝ q4 q81)
                                          (@Eq.refl Bool true)
                                        have q84 := @Cash.L.topD ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                        have q85 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre ε 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q86 := Cash.Proof.both _ _ _ _ _ _ _ q18 q85 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q87 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ ε _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normNeg ℝ _ ε q5 _ (@Cash.Proof.normAtom ℝ q4 ε) q61)
                                          (@Cash.Proof.aj ℝ _ _ _)) small
                                        have q89 := fun (q3 : Cash.L.D q7 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q5) (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q9
                                          (@Cash.Proof.azr ℝ q4 q7) _ _ 6 _ (Cash.L.refute _ _ q83) q84 (Cash.L.negD _ _ 5 q86 (Cash.L.packD _ _ q87)) q3 rfl
                                        have q90 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q91 := @Cash.L.unpackD ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q90 (Cash.L.refute _ _ q89))
                                        have q94 := fun (q92 : Cash.L.D q81 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q5) q76 q77 q79 _ _ _ _ (@Cash.L.topD ℝ q4 q5) q51 q75 q92 rfl
                                        have q95 := @Cash.L.unpackD ℝ q4 q81 Cash.Proof.Kind.ge (Cash.L.refute _ _ q94)
                                        let q97 := Cash.Proof.leaf ⟨4, 0, 0⟩ q14
                                        let q98 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q97) 1 Cash.Proof.eps)
                                        let q99 := Cash.Proof.node q98 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps))
                                        have q100 := @Cash.Proof.cLeaf ℝ q4 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q101 := Cash.Proof.left1 _ _ _ _ _ q100 (@Cash.Proof.azr ℝ q4 q97)
                                        have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q14) rfl
                                        have q103 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q102 (@Cash.L.topD ℝ q4 q15)
                                        have q105 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q14) rfl
                                        have q106 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q4 q34) rfl
                                        have q107 := @Cash.Proof.aj ℝ q4 q15 (Cash.Proof.leaf ⟨0, 1, 3⟩ q34)
                                        have q109 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q34) rfl
                                        have q110 := @Cash.Proof.aj ℝ q4 q97 (Cash.Proof.leaf ⟨0, 1, 0⟩ q34)
                                        have q112 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp w)) (@Cash.Proof.normAtom ℝ q4 (log (rexp w)))
                                        have q113 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q114 := Cash.Proof.left1 _ _ _ _ _ q113 (@Cash.Proof.azr ℝ q4 q98)
                                        let q119 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps)
                                        let q120 := Cash.Proof.node q98 (Cash.Proof.node q80 q119)
                                        have q121 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp w)) (@Cash.Proof.normAtom ℝ q4 (rexp w)) (@Cash.Proof.normAtom ℝ q4 ((rexp w)⁻¹)))
                                          (@Cash.Proof.normAtom ℝ q4 (log (rexp w)⁻¹))
                                        have q122 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg q97) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q123 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q124 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q12))) 1 Cash.Proof.eps))
                                        have q125 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q12))) 1 Cash.Proof.eps))
                                        have q126 := Cash.Proof.both _ _ _ _ _ _ _ q122 (Cash.Proof.left1 _ _ _ _ _ q123 q124) q125
                                        have q127 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q97) q121 q76 q56 (@Cash.Proof.aj ℝ q4 q98 q119) q126
                                        have q128 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg q97) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q129 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q130 := Cash.Proof.both _ _ _ _ _ _ _ q78 q129 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q131 := Cash.Proof.both _ _ _ _ _ _ _ q128 q130 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q133 := fun (q118 : Cash.L.D q120 3) => Cash.L.orClash _ _ _ _ q127 (@Cash.L.posScaleD ℝ _ _ _ _ 3 (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q50 (@Cash.L.weaken ℝ _ _ 1 3 (@Eq.refl Bool true)
                                          (Cash.L.refute _ _ q48))) (Cash.L.negD _ _ _ q131 q118)
                                        have q134 := @Cash.L.unpackD ℝ q4 q120 Cash.Proof.Kind.eq (Cash.L.refute _ _ q133)
                                        have q135 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg q97) 1 Cash.Proof.eps)
                                        have q136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q135 (@Eq.refl Bool true)
                                        have q137 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps)
                                        have q138 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q137 rfl
                                        have q139 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q12))) 1 Cash.Proof.eps)
                                        have q140 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q139 (@Eq.refl Bool true)
                                        have q141 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q12))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                          (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps))
                                        have q142 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q97) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                          ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q12))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps)))
                                        have q143 := Cash.Proof.mulL _ _ _ _ _ _ q136 (Cash.Proof.mulL _ _ _ _ _ _ q140 q138 q141) q142
                                        have q144 := And.right (And.right (Cash.L.Rules.inv (rexp w)))
                                        have q145 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q146 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (rexp w))) q145
                                        have q147 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (rexp w)⁻¹)) q129
                                        have q148 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps))
                                        have q149 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q146 q147 q148) q144
                                        have q150 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ q119 _ _ _ _ q123 q113 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (Cash.L.packD _ _ q149)
                                        have q151 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q119 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq q150
                                        have q152 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps))
                                        have q153 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q12))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                          (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps))
                                        have q154 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q123 q152) q153
                                        have q155 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q97) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                          ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q12))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps)))
                                        have q156 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q134 q143) q151 (Cash.Proof.left1 _ _ _ _ _ q154 q155)
                                        have q159 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q161 := fun (q1 : ¬4 * HR.rad K ≤ rexp w) => have q104 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q97 _ _ q54 q36 (@Cash.Proof.aj ℝ _ q97 _))
                                          (Cash.Proof.negLE _ _ _ q1) :); have q108 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q105 q106 q107) (Cash.L.packD _ _ q104) :);
                                          have q111 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q102 q109 q110) q108 :); have q116 := (fun (q96 : Cash.L.D q99 6) =>
                                          Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q97) q112 q101 q114 _ 1 _ _ q103 (Cash.L.packD _ _ q43) q111 q96 (@Eq.refl Bool true) :);
                                          have q117 := (@Cash.L.unpackD ℝ q4 q99 Cash.Proof.Kind.gt (Cash.L.refute _ _ q116) :); have q157 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q117 q156 (@Cash.Proof.both ℝ _ q98 _ _ _ _ _ _ q128
                                          (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q113 q124) q125) :); have q158 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q95 q157 q79 :);
                                          have q160 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q91 q158 q159 :); (Cash.Proof.hfalse q160 :)
                                        exact Classical.byContradiction q161))
  exact ⟨u,hu,y,r,j.trans c,de.trans (add_le_add e (by (set_option backward.isDefEq.respectTransparency false in
                                                        rename_i qi1 qi2 _ _ _ _
                                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                        have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                        let q4 := rexp (w - v)
                                                        let q5 : ℝ := Nat.cast (wing k u).L
                                                        have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                        let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                        let q9 := q5⁻¹
                                                        let q10 := Cash.Proof.pre q9 1 Cash.Proof.eps
                                                        let q11 := Cash.Proof.pre q5 1 q10
                                                        let q12 := Cash.Proof.pre q4 1 q11
                                                        let q13 := Cash.Proof.leaf ⟨3, 0, 1⟩ q12
                                                        let q14 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q13
                                                        let q15 := (rexp w)⁻¹
                                                        let q16 := Cash.Proof.pre (HR.rad K) 1 (Cash.Proof.pre q15 1 q11)
                                                        let q17 := Cash.Proof.leaf ⟨2, 0, 0⟩ q16
                                                        let q18 := Cash.Proof.node q14 q17
                                                        let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                                                        let q20 := Cash.Proof.pre q15 1 Cash.Proof.eps
                                                        let q21 := Cash.Proof.pre (HR.rad K) 1 q20
                                                        let q22 := Cash.Proof.leaf ⟨0, 2, 0⟩ q21
                                                        let q23 := Cash.Proof.node q19 q22
                                                        let q24 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                                        let q25 := Cash.Proof.leaf ⟨0, 3, 1⟩ q24
                                                        let q26 := Cash.Proof.node q23 q25
                                                        let q27 := Cash.Proof.node q18 q26
                                                        have q28 := Cash.Proof.preL q15 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q11)
                                                        have q29 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL (HR.rad K) _ _ _ 1 q28) (@Eq.refl Bool true)
                                                        have q30 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q11)
                                                        have q31 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 1⟩) (⟨0, 1, 0⟩) (⟨3, 0, 1⟩) q30 rfl
                                                        have q32 := Cash.Proof.mulL _ _ _ _ _ _ q29 q31 (@Cash.Proof.ajs ℝ q8 q17 q13)
                                                        have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q8 q21) rfl
                                                        have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 1⟩) (⟨1, 0, 0⟩) (⟨0, 3, 1⟩) (@Cash.Proof.epsR ℝ q8 q24) rfl
                                                        have q35 := Cash.Proof.mulL _ _ _ _ _ _ q33 q34 (@Cash.Proof.aj ℝ q8 q22 q25)
                                                        let q36 := Cash.Proof.node q13 q17
                                                        have q37 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.node q22 q25) q36
                                                        have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                        have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q8 q11) rfl
                                                        have q40 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q19
                                                        have q41 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q13
                                                        have q42 := @Cash.Proof.right0 ℝ _ q13 q17 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q14 q18 q41 (@Cash.Proof.aj ℝ q8 q14 q17)
                                                        have q43 := @Cash.Proof.right0 ℝ _ q22 q25 q19 q23 q26 (@Cash.Proof.aj ℝ q8 q19 q22) (@Cash.Proof.aj ℝ q8 q23 q25)
                                                        have q44 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q19 q36 (Cash.Proof.node q22 q25) q18 q26 q27 q42 q43 (@Cash.Proof.aj ℝ q8 q18 q26)
                                                        have q45 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q38 q39 q40) (Cash.Proof.mulR _ _ _ _ _ _ q35 q32 q37) q44
                                                        let q47 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q19
                                                        have q48 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 q5))
                                                        let q50 := Cash.Proof.pre q5 1 Cash.Proof.eps
                                                        have q51 := @Cash.Proof.cLeaf ℝ q8 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q52 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q5) q51
                                                        let q53 := Cash.Proof.leaf ⟨0, 1, 0⟩ q50
                                                        have q54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q52 (@Cash.Proof.azl ℝ q8 q53)
                                                        let q57 := Cash.Proof.leaf ⟨1, 0, 0⟩ q50
                                                        have q58 := And.left (And.right (@Cash.Rules.inv_rule ℝ q8 q5))
                                                        have q60 := @Cash.Proof.cLeaf ℝ q8 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q61 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q9) q60
                                                        have q62 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
                                                        have q63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q61 q62
                                                        have q66 := Cash.Proof.preL q15 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q10)
                                                        have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (HR.rad K) _ _ _ 1 q66) (@Eq.refl Bool true)
                                                        have q68 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q10)
                                                        have q69 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 3⟩) (⟨1, 0, 0⟩) (⟨3, 0, 3⟩) q68 rfl
                                                        let q70 := Cash.Proof.pre (HR.rad K) 1 (Cash.Proof.pre q15 1 q10)
                                                        let q71 := Cash.Proof.leaf ⟨1, 0, 0⟩ q70
                                                        let q72 := Cash.Proof.pre q4 1 q10
                                                        let q73 := Cash.Proof.leaf ⟨3, 0, 3⟩ q72
                                                        have q74 := Cash.Proof.mulL _ _ _ _ _ _ q67 q69 (@Cash.Proof.aj ℝ q8 q71 q73)
                                                        let q76 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
                                                        have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q24) rfl
                                                        have q78 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q8)
                                                          (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (w - v)))
                                                        have q79 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q8 (⟨3, 0, 0⟩) rfl) q77 (Cash.L.packD _ _ q78)
                                                        have q80 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q8 q21) rfl
                                                        have q81 := @Cash.Proof.cLeaf ℝ q8 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q83 := Cash.Proof.preL (HR.rad K) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q20)
                                                        have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q83 rfl
                                                        let q86 := Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps
                                                        let q87 := Cash.Proof.leaf ⟨1, 0, 0⟩ q86
                                                        have q88 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q89 := Cash.Proof.left0 _ _ _ _ _ q88 (@Cash.Proof.azl ℝ q8 q87)
                                                        have q90 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 0⟩) rfl)
                                                        have q91 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q92 := @Cash.Proof.cLeaf ℝ q8 q86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q93 := Cash.Proof.both _ _ _ _ _ _ _ q91 q92 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                        have q94 := @Cash.Proof.cLeaf ℝ q8 q86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q95 := Cash.Proof.both _ _ _ _ _ _ _ q88 q94 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                        have q96 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q87 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q91)
                                                          (@Cash.Proof.ajs ℝ _ q87 _)) (@HR.one_le_rad _ _ qi2)
                                                        have q97 := Cash.L.negD _ _ 6 q93 (Cash.L.negD _ _ 5 q95 (Cash.L.packD _ _ q96))
                                                        have q99 := fun (q85 : Cash.L.D q87 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q87) (@Cash.L.linkOne ℝ q8 Cash.L.Rules.realLaw) q89
                                                          (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q85 q90 q97 (@Cash.L.topD ℝ _ _) rfl
                                                        have q101 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 (rexp w)))
                                                        have q107 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (rexp w) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q108 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (rexp w)) q107
                                                        have q109 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp w) 1 Cash.Proof.eps))
                                                        have q110 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q108 q109
                                                        have q112 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                        have q113 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp w) 1 Cash.Proof.eps))
                                                        have q114 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (rexp w)) q112 q113
                                                        have q115 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q114 (And.left (Cash.L.Rules.exp w))
                                                        have q117 := fun (q106 : rexp w ≤ 0) => have q111 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q110 q106 :); have q116 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q111)
                                                          (Cash.L.negD _ _ 1 q107 (Cash.L.packD _ _ q115)) :); (Cash.L.botD _ q116 :)
                                                        have q118 := fun (q100 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q20) 6) => have q105 := (fun (q102 : 0 < q15) => have q103 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                                                          (@Cash.Proof.normSub ℝ _ q15 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q15) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z))
                                                          (@Cash.Proof.azr ℝ _ _)) q102 :); have q104 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q103) q100 :); (Cash.L.botD _ q104 :) :); (Or.elim (And.left q101) q105 q117 :)
                                                        have q120 := fun (q82 : Cash.L.D q76 6) => Cash.L.Product.conflict _ _ _ q84 _ _ _ (Cash.L.refute _ _ q99) (Cash.L.refute _ _ q118) q82 rfl
                                                        have q121 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q8 (⟨4, 0, 0⟩) rfl) q80 (Cash.L.negD _ _ _ q81 (Cash.L.refute _ _ q120))
                                                        let q122 := Cash.Proof.leaf ⟨3, 0, 0⟩ q24
                                                        have q123 := @Cash.Proof.cLeaf ℝ q8 q21 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                        have q124 := Cash.L.linkNeg _ _ _ (@Cash.L.linkAtom ℝ _ _ _) q123
                                                        let q125 := Cash.Proof.leaf ⟨4, 0, 0⟩ q21
                                                        have q126 := @Cash.Proof.left0 ℝ _ q125 q122 (Cash.Proof.leaf ⟨0, 4, 0⟩ q21) Cash.Proof.z q122 q123 (@Cash.Proof.azl ℝ q8 q122)
                                                        let q127 := Cash.Proof.pre (Cash.L.Lg q125) 1 Cash.Proof.eps
                                                        have q128 := @Cash.Proof.cLeaf ℝ q8 q127 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        let q129 := Cash.Proof.pre (Cash.L.Lg q122) 1 Cash.Proof.eps
                                                        have q130 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q129)
                                                        have q131 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q21) rfl
                                                        have q132 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 3⟩) (⟨4, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q24) rfl
                                                        have q133 := Cash.Proof.mulL _ _ _ _ _ _ q131 q132 (@Cash.Proof.aj ℝ q8 q125 q122)
                                                        have q135 := @Cash.Proof.cLeaf ℝ q8 q127 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q136 := @Cash.Proof.cLeaf ℝ q8 q129 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        let q137 := Cash.Proof.leaf ⟨1, 0, 0⟩ q127
                                                        have q138 := @Cash.Proof.both ℝ _ q137 (Cash.Proof.leaf ⟨0, 1, 0⟩ q129) (Cash.Proof.leaf ⟨0, 1, 0⟩ q127) (Cash.Proof.leaf
                                                          ⟨1, 0, 0⟩ q129) Cash.Proof.z Cash.Proof.z Cash.Proof.z q135 q136 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                        have q139 := @Cash.L.topD ℝ q8 (Cash.Proof.node q137 (Cash.Proof.leaf ⟨0, 1, 0⟩ q129))
                                                        have q141 := fun (q75 : Cash.L.D (Cash.Proof.node q76 (Cash.Proof.leaf ⟨3, 0, 3⟩ q24)) 6) => have q134 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨4, 0, 0⟩) rfl) q133 q75 :);
                                                          (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q122) q124 q126 (Cash.Proof.left0 _ _ _ _ _ q128 q130) _ _ _ 7 q79 q121 q134
                                                             (Cash.L.negD _ _ _ q138 q139) (@Eq.refl Bool true) :)
                                                        let q143 := Cash.Proof.node q71 q73
                                                        let q144 := Cash.Proof.pre ε 1 Cash.Proof.eps
                                                        have q145 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ q144)
                                                        have q146 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q70) rfl
                                                        have q147 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 3⟩) (⟨4, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q72) rfl
                                                        have q148 := Cash.Proof.mulL _ _ _ _ _ _ q146 q147 (@Cash.Proof.aj ℝ _ _ _)
                                                        have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q144) rfl
                                                        let q152 := Cash.Proof.leaf ⟨1, 0, 0⟩ q144
                                                        have q153 := @Cash.Proof.cLeaf ℝ q8 q144 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        let q154 := Cash.Proof.leaf ⟨0, 1, 0⟩ q144
                                                        have q155 := @Cash.Proof.left1 ℝ _ q125 q154 q152 Cash.Proof.z q125 q153 (@Cash.Proof.azr ℝ q8 q125)
                                                        have q156 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨4, 0, 0⟩) rfl) q131 (Cash.L.refute _ _ q120)
                                                        have q157 := @Cash.Rules.div_rule ℝ q8 (4 * HR.rad K) (rexp w)
                                                        have q158 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q86) rfl
                                                        have q159 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 4) (@Cash.Proof.normAtom ℝ q8 (HR.rad K)) q158
                                                        have q160 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q83 rfl
                                                        have q161 := Cash.Proof.normMul _ _ _ _ _ q159 (@Cash.Proof.normAtom ℝ q8 q15) q160
                                                        have q162 := Cash.Proof.normNeg _ _ _ (Eq.trans q157 q161) q123
                                                        have q163 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 ε) q162 (@Cash.Proof.ajs ℝ _ q152 _)
                                                        have q164 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q163 big
                                                        have q165 := @Cash.Proof.cLeaf ℝ q8 q21 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                        have q166 := @Cash.Proof.cLeaf ℝ q8 q144 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q167 := Cash.Proof.both _ _ _ _ _ _ _ q165 q166 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                        have q168 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q21) rfl
                                                        have q169 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q8 q144) rfl
                                                        have q170 := @Cash.Proof.aj ℝ q8 q76 (Cash.Proof.leaf ⟨0, 1, 3⟩ q144)
                                                        have q171 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q168 q169 q170) (Cash.L.negD _ _ 5 q167 (Cash.L.packD _ _ q164))
                                                        have q172 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q144) rfl
                                                        have q173 := Cash.Proof.mulL _ _ _ _ _ _ q131 q172 (@Cash.Proof.aj ℝ q8 q125 q154)
                                                        have q174 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨4, 0, 0⟩) rfl) q173 q171
                                                        let q175 := Cash.Proof.pre (Cash.L.Lg q152) 1 Cash.Proof.eps
                                                        have q176 := @Cash.Proof.cLeaf ℝ q8 q175 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q177 := Cash.Proof.left1 _ _ _ _ _ q176 (@Cash.Proof.azr ℝ q8 q137)
                                                        have q178 := @Cash.L.topD ℝ q8 (Cash.Proof.node q137 (Cash.Proof.leaf ⟨0, 1, 0⟩ q175))
                                                        have q180 := fun (q151 : Cash.L.D q152 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q125)
                                                          (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q152) q155 q177 _ _ _ _ q156 q151 q174 q178 (@Eq.refl Bool true)
                                                        have q181 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q150 (Cash.L.refute _ _ q180)
                                                        have q182 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q24) rfl
                                                        have q183 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 3) (@Cash.Proof.normAtom ℝ q8 q4) q182
                                                        have q184 := Cash.Proof.normAdd _ _ _ _ _ (Eq.trans q157 q161) q183 (@Cash.Proof.aj ℝ q8 q125 q122)
                                                        have q185 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (Cash.Proof.preL (HR.rad K) _ _ _ 1 q66) rfl
                                                        have q186 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q68 rfl
                                                        have q187 := Cash.Proof.mulL _ _ _ _ _ _ q185 q186 (@Cash.Proof.aj ℝ _ _ _)
                                                        have q188 := Cash.Proof.normMul _ _ _ _ _ q184 (@Cash.Proof.normAtom ℝ q8 q9) q187
                                                        have q189 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q144) rfl
                                                        have q190 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 2) (@Cash.Proof.normAtom ℝ q8 ε) q189
                                                        have q191 := @Cash.Proof.cLeaf ℝ q8 q144 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                        have q192 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ q5) q188) (Cash.Proof.normNeg _ _ _ q190 q191) (@Cash.Proof.aj ℝ _ _ _)
                                                        have q194 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q144) rfl
                                                        let q195 := Cash.Proof.leaf ⟨0, 1, 1⟩ q144
                                                        have q196 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q70) rfl
                                                        have q197 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 3⟩) (⟨3, 0, 3⟩) (@Cash.Proof.epsR ℝ q8 q72) rfl
                                                        have q198 := Cash.Proof.mulL _ _ _ _ _ _ q196 q197 (@Cash.Proof.aj ℝ q8 q71 q73)
                                                        have q199 := Cash.Proof.mulL _ _ _ _ _ _ q198 q194 (@Cash.Proof.aj ℝ q8 q143 q195)
                                                        have q201 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q8 q144) rfl
                                                        have q202 := Cash.Proof.mulL _ _ _ _ _ _ q148 q201 (@Cash.Proof.aj ℝ _ _ _)
                                                        let q204 := Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ q70) (Cash.Proof.leaf ⟨3, 0, 0⟩ q72)
                                                        have q205 := @Cash.Proof.cLeaf ℝ q8 q144 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q206 := @Cash.Proof.left1 ℝ _ q204 (Cash.Proof.leaf ⟨0, 2, 0⟩ q144) (Cash.Proof.leaf ⟨2, 0, 0⟩ q144) Cash.Proof.z q204 q205 (@Cash.Proof.azr ℝ q8 q204)
                                                        let q207 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ q144)) 1 Cash.Proof.eps
                                                        have q208 := @Cash.Proof.cLeaf ℝ q8 q207 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        let q209 := Cash.Proof.pre (Cash.L.Lg q204) 1 Cash.Proof.eps
                                                        have q210 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q209)
                                                        have q211 := @Cash.Proof.cLeaf ℝ q8 q207 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q212 := @Cash.Proof.cLeaf ℝ q8 q209 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q213 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q207) (Cash.Proof.leaf ⟨0, 1, 0⟩ q209) (Cash.Proof.leaf ⟨0, 1, 0⟩ q207) (Cash.Proof.leaf
                                                          ⟨1, 0, 0⟩ q209) Cash.Proof.z Cash.Proof.z Cash.Proof.z q211 q212 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                        have q214 := @Cash.L.topD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q207) (Cash.Proof.leaf ⟨0, 1, 0⟩ q209))
                                                        have q222 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                        have q223 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q5) q222 (@Cash.Proof.azr ℝ q8 q57)
                                                        have q232 := @Cash.Proof.cLeaf ℝ q8 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q233 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q10)
                                                        have q234 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q233 rfl
                                                        have q235 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q5) (@Cash.Proof.normAtom ℝ q8 q9) q234
                                                        have q236 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) (Cash.Proof.normNeg _ _ _ q235 q232) q40
                                                        have q244 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q8 q16) rfl
                                                        have q245 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                        have q246 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 3, 1⟩) (@Cash.Proof.epsR ℝ q8 q12) rfl
                                                        have q247 := Cash.Proof.mulL _ _ _ _ _ _ q245 q246 (@Cash.Proof.aj ℝ _ _ _)
                                                        have q248 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 3, 1⟩ q12)) (Cash.Proof.leaf ⟨0, 2, 0⟩ q16)
                                                        have q249 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 1⟩) (⟨0, 1, 0⟩) (⟨3, 0, 1⟩) (@Cash.Proof.epsR ℝ q8 q24) rfl
                                                        have q250 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q11) rfl
                                                        have q251 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q21) rfl
                                                        have q252 := Cash.Proof.mulL _ _ _ _ _ _ q250 q251 (@Cash.Proof.aj ℝ _ _ _)
                                                        have q253 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨2, 0, 0⟩ q21)) (Cash.Proof.leaf ⟨3, 0, 1⟩ q24)
                                                        have q254 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q247 q244 q248) (Cash.Proof.mulL _ _ _ _ _ _ q252 q249 q253) (@Cash.Proof.aj ℝ _ _ _)
                                                        have q256 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q144) rfl
                                                        have q257 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q70) rfl
                                                        have q258 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 3⟩) (⟨2, 0, 0⟩) (⟨3, 0, 1⟩) (@Cash.Proof.epsR ℝ q8 q72) rfl
                                                        have q259 := Cash.Proof.mulL _ _ _ _ _ _ q257 q258 (@Cash.Proof.aj ℝ _ _ _)
                                                        have q260 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q70) (Cash.Proof.leaf ⟨3, 0, 1⟩ q72)) q154
                                                        have q262 := @Cash.Proof.cLeaf ℝ q8 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q263 := @Cash.Proof.cLeaf ℝ q8 q12 (⟨0, 3, 3⟩) (⟨3, 0, 3⟩) rfl
                                                        have q264 := Cash.Proof.both _ _ _ _ _ _ _ q262 q263 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                        have q265 := @Cash.Proof.cLeaf ℝ q8 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q266 := @Cash.Proof.cLeaf ℝ q8 q72 (⟨3, 0, 3⟩) (⟨0, 3, 3⟩) rfl
                                                        have q267 := Cash.Proof.both _ _ _ _ _ _ _ q265 q266 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                        have q268 := Cash.Proof.both _ _ _ _ _ _ _ q264 q267 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                        have q269 := @Cash.Proof.cLeaf ℝ q8 q144 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                        let q270 := Cash.Proof.pre ε 1 q50
                                                        have q271 := @Cash.Proof.cLeaf ℝ q8 q270 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                        have q272 := Cash.Proof.both _ _ _ _ _ _ _ q271 q269 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                        have q273 := Cash.Proof.both _ _ _ _ _ _ _ q268 q272 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                        let q275 := Cash.Proof.leaf ⟨0, 3, 3⟩ q12
                                                        let q276 := Cash.Proof.node q71 q275
                                                        let q277 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
                                                        let q278 := Cash.Proof.node q277 q73
                                                        have q279 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q70) rfl
                                                        have q280 := Cash.Proof.preR q5 _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q10)
                                                        have q281 := Cash.Proof.preL (HR.rad K) _ _ _ 1 (Cash.Proof.preL q15 _ _ _ 1 q280)
                                                        have q282 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q281 rfl
                                                        have q283 := Cash.Proof.mulR _ _ _ _ _ _ q279 q282 (@Cash.Proof.aj ℝ q8 q71 q277)
                                                        have q284 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 3⟩) (⟨1, 0, 0⟩) (⟨3, 0, 3⟩) (@Cash.Proof.epsR ℝ q8 q72) rfl
                                                        have q285 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 3⟩) (⟨0, 1, 0⟩) (⟨0, 3, 3⟩) (Cash.Proof.preL q4 _ _ _ 1 q280) rfl
                                                        have q286 := Cash.Proof.mulR _ _ _ _ _ _ q284 q285 (@Cash.Proof.ajs ℝ q8 q73 q275)
                                                        have q287 := @Cash.Proof.both ℝ _ q71 q277 q275 q73 q276 q278 (Cash.Proof.node q276 q278) (@Cash.Proof.aj ℝ q8 q71 q275) (@Cash.Proof.aj ℝ q8 q277 q73) (@Cash.Proof.aj ℝ q8 q276 q278)
                                                        have q288 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q144) rfl
                                                        have q289 := Cash.Proof.preL ε _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q50)
                                                        have q290 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q289 rfl
                                                        have q291 := Cash.Proof.mulR _ _ _ _ _ _ q288 q290 (@Cash.Proof.ajs ℝ _ q195 _)
                                                        have q292 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q283 q286 q287) q291 (@Cash.Proof.aj ℝ _ _ _)
                                                        have q295 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q52 (@Cash.Proof.azl ℝ q8 q53)
                                                        have q301 := @Cash.Proof.cLeaf ℝ q8 q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q302 := Cash.Proof.both _ _ _ _ _ _ _ q91 q301 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                        have q311 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q8 q70) rfl
                                                        have q312 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 3⟩) (⟨2, 0, 0⟩) (⟨3, 0, 1⟩) (@Cash.Proof.epsR ℝ q8 q12) rfl
                                                        have q313 := Cash.Proof.mulL _ _ _ _ _ _ q311 q312 (@Cash.Proof.aj ℝ _ _ q13)
                                                        have q314 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q16) rfl
                                                        have q315 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 3⟩) (⟨2, 0, 0⟩) (⟨0, 3, 1⟩) (@Cash.Proof.epsR ℝ q8 q72) rfl
                                                        have q316 := Cash.Proof.mulL _ _ _ _ _ _ q314 q315 (@Cash.Proof.aj ℝ _ q17 _)
                                                        let q317 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ q70) q13
                                                        let q318 := Cash.Proof.node q17 (Cash.Proof.leaf ⟨0, 3, 1⟩ q72)
                                                        have q319 := Cash.Proof.mulL _ _ _ _ _ _ q313 q316 (@Cash.Proof.aj ℝ q8 q317 q318)
                                                        have q320 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q270) rfl
                                                        have q321 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q144) rfl
                                                        have q322 := Cash.Proof.mulL _ _ _ _ _ _ q320 q321 (@Cash.Proof.aj ℝ _ _ q152)
                                                        let q323 := Cash.Proof.leaf ⟨0, 1, 0⟩ q270
                                                        have q324 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q317 q318) (Cash.Proof.node q323 q152)
                                                        have q326 := @Cash.Proof.right1 ℝ _ q323 q152 q154 Cash.Proof.z q323 q153 (@Cash.Proof.azr ℝ q8 q323)
                                                        have q327 := @Cash.Proof.cLeaf ℝ q8 q70 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                        have q328 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q70) q13 (Cash.Proof.leaf ⟨2, 0, 0⟩ q70) Cash.Proof.z q13 q327 (@Cash.Proof.azl ℝ q8 q13)
                                                        have q329 := @Cash.Proof.cLeaf ℝ q8 q72 (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) rfl
                                                        have q330 := @Cash.Proof.right1 ℝ _ q17 (Cash.Proof.leaf ⟨0, 3, 1⟩ q72) (Cash.Proof.leaf ⟨3, 0, 1⟩ q72) Cash.Proof.z q17 q329 (@Cash.Proof.azr ℝ q8 q17)
                                                        have q331 := Cash.Proof.both _ _ _ _ _ _ _ q328 q330 (@Cash.Proof.aj ℝ q8 q13 q17)
                                                        have q332 := Cash.Proof.both _ _ _ _ _ _ _ q331 q326 (@Cash.Proof.aj ℝ q8 q36 q323)
                                                        have q334 := @Cash.Proof.cLeaf ℝ q8 q144 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
                                                        have q335 := Cash.Proof.both _ _ _ _ _ _ _ q81 q334 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                        have q336 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q21) (Cash.Proof.leaf ⟨1, 0, 3⟩ q144)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q335 q171)
                                                        have q337 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q8 q21) rfl
                                                        have q338 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q8 q144) rfl
                                                        have q339 := @Cash.Proof.aj ℝ q8 q22 (Cash.Proof.leaf ⟨1, 0, 1⟩ q144)
                                                        have q340 := Cash.Proof.hmul _ _ _ _ _ q336 (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q337 q338 q339)
                                                        let q343 := Cash.Proof.leaf ⟨1, 0, 0⟩ q270
                                                        let q344 := Cash.Proof.node q343 q154
                                                        have q345 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q144) rfl
                                                        have q346 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q289 rfl
                                                        have q347 := Cash.Proof.mulR _ _ _ _ _ _ q345 q346 (@Cash.Proof.ajs ℝ q8 q152 q323)
                                                        have q348 := @Cash.Proof.cLeaf ℝ q8 q270 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q349 := Cash.Proof.both _ _ _ _ _ _ _ q348 q153 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                        let q355 := Cash.Proof.node q343 q19
                                                        have q356 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q343 q19) (@Cash.Proof.aj ℝ q8 q355 q154)
                                                        have q357 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q355 q154)
                                                        have q359 := @Cash.Proof.cLeaf ℝ q8 q24 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                                                        have q360 := @Cash.Proof.aj ℝ q8 q152 (Cash.Proof.leaf ⟨0, 3, 0⟩ q24)
                                                        have q361 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 ε) (Cash.Proof.normNeg _ _ _ q183 q359) q360
                                                        have q362 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q361 b
                                                        have q363 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q8 q144) rfl
                                                        have q364 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨1, 0, 1⟩) (⟨0, 3, 1⟩) (@Cash.Proof.epsR ℝ q8 q24) rfl
                                                        have q365 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 1⟩ q144) q25
                                                        have q366 := Cash.Proof.hmul _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q362)) (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q363 q364 q365)
                                                        have q367 := @Cash.Proof.aLeaf ℝ q8 q144 (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                        let q368 := Cash.Proof.node q195 q25
                                                        have q369 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 1⟩ q144) q25 q154 q195 q368 q367 (@Cash.Proof.aj ℝ q8 q195 q25)
                                                        have q370 := Cash.Proof.left1 _ _ _ _ _ q369 (@Cash.Proof.aj ℝ q8 q355 q368)
                                                        have q371 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q355 q368)
                                                        have q373 := @Cash.Proof.ajs ℝ q8 q13 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                        have q374 := Cash.Proof.left0 _ _ _ _ _ q373 (@Cash.Proof.aj ℝ q8 q14 q17)
                                                        have q375 := @Cash.Proof.cLeaf ℝ q8 q270 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q376 := @Cash.Proof.both ℝ _ q323 q22 q343 q19 Cash.Proof.z q23 q23 q375 (@Cash.Proof.ajs ℝ q8 q22 q19) (@Cash.Proof.azl ℝ q8 q23)
                                                        have q377 := @Cash.Proof.cLeaf ℝ q8 q144 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                        have q378 := @Cash.Proof.right0 ℝ _ q195 q25 (Cash.Proof.leaf ⟨1, 0, 1⟩ q144) Cash.Proof.z q25 q377 (@Cash.Proof.azl ℝ q8 q25)
                                                        have q379 := @Cash.Proof.both ℝ _ (Cash.Proof.node q323 q22) (Cash.Proof.leaf ⟨1, 0, 1⟩ q144) q355 q368 q23 q25 q26 q376 q378 (@Cash.Proof.aj ℝ q8 q23 q25)
                                                        have q380 := Cash.Proof.both _ _ _ _ _ _ _ q374 q379 (@Cash.Proof.aj ℝ q8 q18 q26)
                                                        have q382 := @Cash.Proof.cLeaf ℝ q8 q16 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q383 := @Cash.Proof.cLeaf ℝ q8 q12 (⟨0, 3, 1⟩) (⟨3, 0, 1⟩) rfl
                                                        have q384 := Cash.Proof.both _ _ _ _ _ _ _ q88 q383 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                        have q385 := Cash.Proof.both _ _ _ _ _ _ _ q384 q382 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                        have q386 := @Cash.Proof.cLeaf ℝ q8 q24 (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) rfl
                                                        have q387 := @Cash.Proof.cLeaf ℝ q8 q21 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                        have q388 := Cash.Proof.both _ _ _ _ _ _ _ q232 q387 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                        have q389 := Cash.Proof.both _ _ _ _ _ _ _ q388 q386 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                        have q390 := Cash.Proof.both _ _ _ _ _ _ _ q385 q389 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                        have q392 := fun (q1 : ¬(4 * HR.rad K / rexp w + 3 * q4) / q5 ≤ 2 * ε) => have q193 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q192 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                          have q200 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 3⟩) rfl) q199 (Cash.L.packD _ _ q193) :); have q203 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8
                                                          (⟨4, 0, 0⟩) rfl) q202 q200 :); have q216 := (fun (q142 : Cash.L.D q143 6) => have q149 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨4, 0, 0⟩) rfl) q148 q142 :);
                                                          (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q204) q145 q206 (Cash.Proof.left0 _ _ _ _ _ q208 q210) _ _ _ 7 q149 q181 q203
                                                          (Cash.L.negD _ _ _ q213 q214) (@Eq.refl Bool true) :) :); have q218 := (fun (q65 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) 6) => Cash.L.Product.conflict _ _ _ q74 _ _ _
                                                          (Cash.L.refute _ _ q141) q65 (Cash.L.refute _ _ q216) rfl :); have q220 := (fun (q59 : q9 ≤ 0) => have q64 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q63 q59 :);
                                                          have q219 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q64) (Cash.L.negD _ _ _ q60 (Cash.L.refute _ _ q218)) :); (Cash.L.botD _ q219 :) :); have q227 := (fun
                                                          (q56 : Cash.L.D q57 6) => have q226 := (fun (q221 : 0 < q5) => have q224 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q223 q221 :); have q225 := (Cash.L.intersect _ 1 _
                                                          (Cash.L.packD _ _ q224) q56 :); (Cash.L.botD _ q225 :) :); (Or.elim q58 q220 q226 :) :); have q228 := (@Cash.L.weaken ℝ _ q57 1 3 rfl (Cash.L.refute _ _ q227) :); have q230 := (fun
                                                          (q49 : q5 = 0) => have q55 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q54 q49 :); have q229 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q55) (Cash.L.negD _ _ _ q51 q228) :);
                                                          (Cash.L.botD _ q229 :) :); have q240 := (fun (q46 : Cash.L.D q47 3) => have q239 := (fun (q231 : q5 * q9 = 1) =>
                                                          have q237 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q236 q231 :); have q238 := (Cash.L.intersect _ 4 _ (Cash.L.packD _ _ q237) q46 :); (Cash.L.botD _ q238 :) :); (Or.elim
                                                          (And.right (And.right q48)) q230 q239 :) :); have q242 := (fun (q7 : Cash.L.D q27 3) => Cash.L.Product.conflict _ _ _ q45 _ _ _ (@Cash.L.topD ℝ _ _)
                                                          (Cash.L.refute _ _ q240) q7 rfl :); have q243 := (@Cash.L.unpackD ℝ q8 q27 Cash.Proof.Kind.eq (Cash.L.refute _ _ q242) :); have q255 := (@Cash.L.unpackD ℝ q8
                                                          (Cash.Proof.node q143 q195) Cash.Proof.Kind.gt q200 :); have q261 := (Cash.Proof.hmul _ _ _ _ _ q255 (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl)
                                                          (Cash.Proof.mulL _ _ _ _ _ _ q259 q256 q260) :); have q298 := (fun (q294 : q5 = 0) => have q296 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q295 q294 :);
                                                          have q297 := (@Cash.L.intersect ℝ _ q53 4 3 (@Cash.L.packD ℝ _ q53 Cash.Proof.Kind.eq q296) (Cash.L.negD _ _ _ q51 q228) :); (Cash.L.botD _ q297 :) :); have q307 := (fun
                                                          (q293 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q53) 1) => have q303 := (@Cash.L.negD ℝ _ (Cash.Proof.node (Cash.Proof.leaf
                                                          ⟨1, 0, 0⟩ Cash.Proof.eps) q53) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q57) 1 q302 q293 :); have q305 := (fun (q299 : 1 ≤ q5) =>
                                                          have q300 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ q57 _ _ (@Cash.Proof.normAtom ℝ q8 q5) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                          (@Cash.Proof.normOne ℝ q8) q91) (@Cash.Proof.ajs ℝ _ q57 _)) q299 :); have q304 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q300) q303 :); (Cash.L.botD _ q304 :) :); (Or.elim
                                                          (Cash.L.Rules.natGap ((wing k u).L)) q298 q305 :) :); have q309 := (fun (q274 : Cash.L.D (Cash.Proof.node (Cash.Proof.node q276 q278) (Cash.Proof.node (Cash.Proof.leaf
                                                          ⟨1, 0, 1⟩ q270) q195)) 1) => Cash.L.Product.conflict _ _ _ q292 _ _ _ q200 (Cash.L.refute _ _ q307) q274 rfl :); have q310 := (@Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.node
                                                          (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q70) (Cash.Proof.leaf ⟨3, 0, 3⟩ q12)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) (Cash.Proof.leaf ⟨0, 3, 3⟩ q72))) (Cash.Proof.node
                                                          (Cash.Proof.leaf ⟨0, 1, 1⟩ q270) (Cash.Proof.leaf ⟨1, 0, 1⟩ q144))) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q273 (Cash.L.refute _ _ q309)) :);
                                                          have q325 := (Cash.Proof.hmul _ _ _ _ _ q310 (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q319 q322 q324) :);
                                                          have q333 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q261 q325 q332 :); have q341 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q333 q340
                                                          (@Cash.Proof.left1 ℝ _ q36 q323 _ _ _ (@Cash.Proof.right0 ℝ _ q22 _ q323 _ _ (@Cash.Proof.aj ℝ _ q323 q22) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q36 _)) :); have q352 := (fun
                                                          (q342 : Cash.L.D q344 2) => have q350 := (@Cash.L.negD ℝ _ q344 (Cash.Proof.node q323 q152) 2 q349 q342 :); (Cash.L.Product.conflict _ _ _ q347 _ _ 1 (Cash.L.refute _ _ q180)
                                                          (Cash.L.refute _ _ q307) q350 (@Eq.refl Bool true) :) :); have q353 := (@Cash.L.unpackD ℝ q8 q344 Cash.Proof.Kind.ge (Cash.L.refute _ _ q352) :);
                                                          have q354 := (@Cash.L.unpackD ℝ q8 q47 Cash.Proof.Kind.eq (Cash.L.refute _ _ q240) :); have q358 := (Cash.Proof.hadd _ _ _ _ _ q353 q354 (Cash.Proof.right1 _ _ _ _ _ q356 q357) :);
                                                          have q372 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q358 q366 (Cash.Proof.left1 _ _ _ _ _ q370 q371) :);
                                                          have q381 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q341 q372 q380 :); have q391 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                                                          (Cash.Proof.heqMul _ _ _ q243 q254) q381 q390 :); (Cash.Proof.hfalse q391 :)
                                                        exact Classical.byContradiction q392)))⟩

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
