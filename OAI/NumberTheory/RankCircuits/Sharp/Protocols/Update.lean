-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Tune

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

/-- Widths above w admit a deficit floor. -/
def Safe (P : Setup F S) (ι : K →+* F) (m : ℕ) (ε w : ℝ) :=
  ∀ w' ≥ w, ∀ t : Wing, t.m = m → ∀ h ∈ t.lot P ι w', -ε ≤ h.d

open Filter Analytic

theorem safe (P : Setup F S) [IsGalois ℚ K] [Destruction P]
    (ι : K →+* F) (m : ℕ) (ε : ℝ) (p : 0 < ε) :
    ∀ᶠ w in atTop, Safe P ι m ε w := by
  obtain ⟨w,h⟩ := eventually_atTop.mp (Wing.floor P ι m p)
  filter_upwards [eventually_ge_atTop w] with z b v c t e l s
  obtain ⟨x,f,rfl⟩ := s
  exact h _ (b.trans c) t e x f

namespace Plan

variable [Spectrum.WAPI] [IsGalois ℚ K] [Laws P] {ι : K →+* F}
variable {p : Plan K} {u A extra w : ℝ} (t : p.Tune u A)
variable (floor : Safe P ι p.t.m p.eps w)
include t floor

theorem hard (r : p.Ready P ι extra) (hmode : p.soft = false)
    (v : p.v ∈ Set.Icc (w+p.g) (w+p.g+1))
    (h) (hh : h ∈ p.t.lot P ι w) :
    ∃ w', w ≤ w' ∧ ∃ h' ∈ p.t.lot P ι w', h'.d ≤ exp (-u) ∧
      h'.x ≤ h.x + (A*u^4) * (max 0 h.d + exp (-u) + (p.t.L:ℝ)⁻¹) + extra := by
  let w' := p.outer + p.t.L * p.eps
  have o : p.outer = p.v + p.t.L * p.eps := by rw [outer,if_neg (by simp [hmode])]
  have fit : exp w + exp p.outer ≤ exp w' := by
    rw [add_comm]
    exact p.shift (by (set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1 qi2 _ _ _
                       have q2 := @Cash.Rules.natNonneg ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) p.t.L
                       have q8 := fun (q1 : ¬w ≤ outer p - p.g) => have q3 : (0 : ℝ) ≤ (Nat.cast p.t.L) := (q2 :); have q4 : (0 : ℝ) < (eps p) := ((And.left (@eps_pos _ _ qi2 p)) :);
                         have q5 : ((outer p - p.g) : ℝ) < w := ((not_le.mp q1) :); have q6 : ((w + p.g) : ℝ) ≤ p.v := ((And.left v) :);
                         (lt_irrefl _ (by linear_combination (mul_nonneg (sub_nonneg.mpr q3) (le_of_lt (sub_pos.mpr q4))) + q5 + (-(1)) * o + q6 : (0 : ℝ) < 0) :)
                       exact Classical.byContradiction q8))
  have le : w ≤ w' := by (set_option backward.isDefEq.respectTransparency false in
                          rename_i qi1 qi2 _ _ _
                          have q2 := @Cash.Rules.natNonneg ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) p.t.L
                          have q10 := fun (q1 : ¬w ≤ w') => have q3 : (0 : ℝ) ≤ (Nat.cast p.t.L) := (q2 :); have q4 : (0 : ℝ) < (eps p) := ((And.left (@eps_pos _ _ qi2 p)) :);
                            have q5 : ((outer p + Nat.cast p.t.L * eps p) : ℝ) < w := ((not_le.mp q1) :); have q6 : ((w + p.g) : ℝ) ≤ p.v := ((And.left v) :); have q7 : (1 : ℝ) ≤ p.C := ((@abs _ _ qi2 p) :);
                            have q8 : (p.C : ℝ) ≤ p.g := ((@large _ _ qi2 p) :);
                            (lt_irrefl _ (by linear_combination (mul_nonneg (sub_nonneg.mpr q3) (le_of_lt (sub_pos.mpr q4))) + (1 / 2) * q5 + (1 / 2) * q6 + (1 / 2) * q7 + (-(1 / 2)) * o + (1 / 2) * q8 : (0 : ℝ) < 0) :)
                          exact Classical.byContradiction q10)
  have d : (w'-p.v)/p.t.L = 2*p.eps := by
    have : w' - p.v = p.t.L * (2*p.eps) := by (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1 qi2 _ _ _
                                               let q2 := w' - p.v
                                               have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                               let q4 := Nat.cast p.t.L * (2 * eps p)
                                               let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                               have q6 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (eps p) 1 Cash.Proof.eps)
                                               have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast p.t.L) _ _ _ 1 q6) rfl
                                               have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast p.t.L)) (@Cash.Proof.normAtom ℝ q5 (eps p)) q7
                                               have q9 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 p.v) q8 (@Cash.Proof.ajs ℝ _ _ _)
                                               have q10 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (outer p) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (outer p)) q10
                                               have q12 := Cash.Proof.normSub _ _ _ _ _ q9 q11 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                               have q13 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q12 o
                                               have q15 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (outer p)) q8 (@Cash.Proof.ajs ℝ _ _ _)
                                               have q16 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre p.v 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 p.v) q16
                                               have q18 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (outer p) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre p.v 1 Cash.Proof.eps))
                                               have q19 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.L) 1 (Cash.Proof.pre (eps p) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                 (Cash.Proof.pre (outer p) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre p.v 1 Cash.Proof.eps)))
                                               have q20 := Cash.Proof.normSub _ _ _ _ _ q15 q17 (Cash.Proof.left1 _ _ _ _ _ q18 q19)
                                               have q21 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Nat.cast p.t.L) 1 (Cash.Proof.pre (eps p) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q22 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre p.v 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q23 := Cash.Proof.both _ _ _ _ _ _ _ q10 q22 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                               have q24 := Cash.Proof.both _ _ _ _ _ _ _ q21 q23 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                               have q25 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q6 rfl
                                               have q26 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 (eps p)) q25
                                               have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL (Nat.cast p.t.L) _ _ _ 1 q6) rfl
                                               have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast p.t.L)) q26 q27
                                               have q29 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Nat.cast p.t.L) 1 (Cash.Proof.pre (eps p) 1 Cash.Proof.eps)) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q30 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.L) 1 (Cash.Proof.pre (eps p) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                 (Cash.Proof.pre (outer p) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.v 1 Cash.Proof.eps)))
                                               have q31 := Cash.Proof.normSub _ _ _ _ _ q28 (Cash.Proof.normNeg _ _ _ q20 q24) (Cash.Proof.right0 _ _ _ _ _ q29 q30)
                                               have q32 := fun (q14 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q4) => Cash.Proof.certify _ _ _ _ q31 q14
                                               have q34 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Nat.cast p.t.L) 1 (Cash.Proof.pre (eps p) 1 Cash.Proof.eps)) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                               have q35 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Nat.cast p.t.L) 1 (Cash.Proof.pre (eps p) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q36 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast p.t.L) 1 (Cash.Proof.pre (eps p) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                 (Cash.Proof.pre (outer p) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre p.v 1 Cash.Proof.eps)))
                                               have q37 := Cash.Proof.normSub _ _ _ _ _ q20 (Cash.Proof.normNeg _ _ _ q28 q34) (Cash.Proof.left0 _ _ _ _ _ q35 q36)
                                               have q38 := fun (q33 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q2) => Cash.Proof.certify _ _ _ _ q37 q33
                                               have q40 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Nat.cast p.t.L) 1 (Cash.Proof.pre (eps p) 1 Cash.Proof.eps))
                                               have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q40 (@Eq.refl Bool true)
                                               have q42 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (outer p) 1 Cash.Proof.eps)
                                               have q43 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q42 rfl
                                               have q44 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre p.v 1 Cash.Proof.eps)
                                               have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q44 rfl
                                               have q46 := Cash.Proof.mulL _ _ _ _ _ _ q41 (Cash.Proof.mulL _ _ _ _ _ _ q43 q45 q18) q36
                                               have q48 := fun (q39 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.L) 1 (Cash.Proof.pre (eps p) 1 Cash.Proof.eps)))
                                                 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (outer p) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.v 1 Cash.Proof.eps))))) =>
                                                 have q47 := (Cash.Proof.hadd _ _ _ _ _ q39 (Cash.Proof.heqMul _ _ _ q13 q46) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q21 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
                                                 (@Eq.refl Bool true)) q16 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q47 :)
                                               have q51 := fun (q1 : ¬q2 = q4) => have q49 := (Or.resolve_left (Or.imp q32 q38 (Cash.Proof.neCases _ _ _ q1)) q48 :); have q50 := (Cash.Proof.hadd _ _ _ _ _ q13 q49
                                                 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q21 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q16 (@Cash.Proof.azl ℝ q5 Cash.Proof.z))
                                                 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q50 :)
                                               exact Classical.byContradiction q51)
    rw [this,mul_div_cancel_left₀ _ (by (set_option backward.isDefEq.respectTransparency false in
                                         rename_i qi1 qi2 _ _ _
                                         let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                         have q4 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                                         have q5 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q5
                                         have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast p.t.m)) q6 (@Cash.Proof.ajs ℝ _ _ _)
                                         have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (And.left (mL p.t))
                                         have q9 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q10 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q11 := Cash.Proof.both _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                         have q12 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q13 := Cash.Proof.both _ _ _ _ _ _ _ q5 q12 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                         have q14 := Cash.L.negD _ _ 6 q13 (Cash.L.negD _ _ 5 q11 (Cash.L.packD _ _ q8))
                                         have q16 := fun (q2 : Cash.L.D (K := ℝ) (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (Cash.Proof.pre (Nat.cast p.t.m) (nat_lit 1) Cash.Proof.eps)) (nat_lit 6)) =>
                                           Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                           (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q2 q4 q14 (@Cash.L.topD ℝ _ _) rfl
                                         have q17 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q18 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast p.t.L)) q18
                                         have q20 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps))
                                         have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q19 q20
                                         have q23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast p.t.L)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q3
                                           (Nat.cast p.t.m)) q10) (@Cash.Proof.ajs ℝ _ _ _)) (Lm p.t)
                                         have q24 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q12 q18 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (Cash.L.packD _ _ q23)
                                         have q25 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))
                                         have q26 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps))
                                         have q27 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))
                                         have q28 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q29 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                         have q30 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q31 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q32 := Cash.Proof.both _ _ _ _ _ _ _ q30 q31 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                         have q33 := @Cash.L.topD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                           (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps)))
                                         have q35 := fun (q1 : @Not (@Ne ℝ (Nat.cast p.t.L) 0)) => have q22 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q21 (Classical.byContradiction q1) :);
                                           (Cash.L.OrderBox.conflict _ _ _ _ _ _ q25 q26 (Cash.Proof.left1 _ _ _ _ _ q17 q27) (Cash.Proof.left0 _ _ _ _ _ q28 q29) _ 4 6 7 (Cash.L.refute _ _ q16) (Cash.L.negD _ _ 4 q17
                                              (Cash.L.packD _ _ q22)) q24 (Cash.L.negD _ _ _ q32 q33) (@Eq.refl Bool true) :)
                                         exact Classical.byContradiction q35))]
  obtain ⟨Δ,nn,k,m,x,e,b,_⟩ := advance r fit h hh
  have i : (p.v-w)/p.t.L ≤ 3*u/p.t.L :=
    div_le_div_of_nonneg_right (by (set_option backward.isDefEq.respectTransparency false in
                                    rename_i qi1 qi2 _ _ _ _
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                    have q3 := And.right (And.right (@Tune.bounds _ _ qi2 _ _ _ t))
                                    have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    have q10 := fun (q1 : ¬p.v - w ≤ 3 * u) => have q5 : (p.g : ℝ) = (2 * u) := ((And.right q3) :); have q6 : ((3 * u) : ℝ) < (p.v - w) := ((not_le.mp q1) :); have q7 : (1 : ℝ) ≤ u := ((And.left
                                      (@Tune.bounds _ _ qi2 _ _ _ t)) :); have q8 : (p.v : ℝ) ≤ (w + p.g + 1) := ((And.right v) :); (lt_irrefl _ (by linear_combination q5 + q6 + q7 + q8 : (0 : ℝ) < 0) :)
                                    exact Classical.byContradiction q10)) (by positivity)
  have cap : Δ ≤ h.d + 3*p.eps + 3*u/p.t.L := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _ _ _ _
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
     have q6 := fun (q1 : ¬Δ ≤ h.d + 3 * eps p + 3 * u / Nat.cast p.t.L) => have q3 : ((-eps p) : ℝ) ≤ k.d := ((floor _ le _ (@rfl ℕ p.t.m) _ m) :); have q4 : ((h.d + 3 * eps p + 3 * u / Nat.cast p.t.L) : ℝ) < Δ := ((not_le.mp q1) :);
       (lt_irrefl _ (by linear_combination q3 + i + e + q4 + d : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q6)
  exact ⟨w',le,k,m,by (set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1 qi2 _ _ _ _
                       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
                       have q7 := fun (q1 : ¬k.d ≤ rexp (-u)) => have q2 : (0 : ℝ) < (eps p) := ((And.left (@eps_pos _ _ qi2 p)) :); have q4 : ((20 * eps p) : ℝ) ≤ (rexp (-u)) := ((@Tune.tiny _ _ qi2 _ _ _ t) :);
                         have q5 : ((rexp (-u)) : ℝ) < k.d := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q2 + (1 / 6) * d + (1 / 6) * q4 + (1 / 6) * q5 + (1 / 6) * b : (0 : ℝ) < 0) :)
                       exact Classical.byContradiction q7),
    by (set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 _ _ _ _
        have q5 := fun (q1 : (¬k.x ≤ h.x + A * u ^ 4 * (max 0 h.d + rexp (-u) + (Nat.cast p.t.L)⁻¹) + extra :)) =>
          have q2 : ((feeFor p Δ) : ℝ) ≤ (A * u ^ 4 * (max 0 h.d + rexp (-u) + (Nat.cast p.t.L)⁻¹) :) := ((@Tune.hard_fee _ _ qi2 _ _ _ t hmode _ _ nn cap) :);
          have q3 : ((h.x + A * u ^ 4 * (max 0 h.d + rexp (-u) + (Nat.cast p.t.L)⁻¹) + extra :) : ℝ) < k.x := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q2 + x + q3 : (0 : ℝ) < 0) :)
        exact Classical.byContradiction q5)⟩

set_option maxHeartbeats 4000000 in
theorem soft_step (r : p.Ready P ι 0) (hmode : p.soft = true)
    (v : p.v ∈ Set.Icc (w - p.t.L * (8*p.C*u)) (w - p.t.L * (8*p.C*u) + 1))
    {W price : ℝ} (q : p.t.q ≤ 2*price)
    (width : W ≤ p.v - p.g)
    (big : 4 * HR.rad K / exp (p.v - p.g) ≤ p.eps)
    (h) (hh : h ∈ p.t.lot P ι w) :
    ∃ w', W ≤ w' ∧ ∃ h' ∈ p.t.lot P ι w',
    ∃ w'', W ≤ w'' ∧ ∃ h'' ∈ p.t.lot P ι w'',
    ∃ Δ : ℝ, 0 ≤ Δ ∧
      Δ ≤ h.d + exp (-u) ∧
      h'.d ≤ h.d - Δ + exp (-u) ∧
      h'.d ≤ A * u ∧
      h'.x ≤ h.x + exp (-u) * (1 + Δ) ∧
      h''.d ≤ Δ + exp (-u) ∧
      h''.x ≤ h.x + A * price * u := by
  let w' := w + p.t.L * p.eps
  have c : u ≤ p.C*u := by (set_option backward.isDefEq.respectTransparency false in
                            rename_i qqi1 qqi2 _ _ _
                            let qq3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                            let qq4 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.C 1 Cash.Proof.eps)
                            let qq5 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq4) 1 Cash.Proof.eps)
                            have qq6 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have qq7 := Cash.Proof.left0 _ _ _ _ _ qq6 (@Cash.Proof.azl ℝ qq3 qq4)
                            have qq8 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 0⟩) rfl)
                            have qq9 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq10 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre p.C 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have qq11 := Cash.Proof.both _ _ _ _ _ _ _ qq9 qq10 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                            have qq12 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre p.C 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq13 := Cash.Proof.both _ _ _ _ _ _ _ qq6 qq12 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                            have qq14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ qq4 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) qq9)
                              (@Cash.Proof.ajs ℝ _ qq4 _)) (@abs _ _ qqi2 p)
                            have qq15 := Cash.L.negD _ _ 6 qq11 (Cash.L.negD _ _ 5 qq13 (Cash.L.packD _ _ qq14))
                            have qq17 := fun (qq2 : Cash.L.D qq5 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq4) (@Cash.L.linkOne ℝ qq3 Cash.L.Rules.realLaw) qq7
                              (@Cash.Proof.azr ℝ qq3 qq5) _ 1 5 _ (@Cash.L.topD ℝ qq3 qq4) qq8 qq15 qq2 rfl
                            have qq18 := @Cash.L.unpackD ℝ qq3 qq5 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq17)
                            let qq20 := Cash.Proof.pre u 1 Cash.Proof.eps
                            let qq21 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq20
                            let qq22 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.C 1 qq20)
                            let qq23 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq21) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq22) 1 Cash.Proof.eps))
                            have qq24 := @Cash.Proof.cLeaf ℝ qq3 qq20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have qq25 := Cash.Proof.left0 _ _ _ _ _ qq24 (@Cash.Proof.azl ℝ qq3 qq22)
                            have qq27 := Cash.Proof.preL p.C _ _ _ 1 (@Cash.Proof.epsL ℝ qq3 qq20)
                            have qq28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq27 rfl
                            have qq31 := fun (qq29 : Cash.L.D qq4 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq4) (@Cash.L.linkOne ℝ qq3 Cash.L.Rules.realLaw) qq7
                              (@Cash.Proof.azr ℝ qq3 qq5) _ 1 5 _ qq29 qq8 qq15 (@Cash.L.topD ℝ qq3 qq5) rfl
                            have qq33 := Cash.Proof.left0 _ _ _ _ _ qq6 (@Cash.Proof.azl ℝ qq3 qq21)
                            have qq34 := Cash.Proof.both _ _ _ _ _ _ _ qq9 qq24 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                            have qq35 := @Cash.Proof.cLeaf ℝ qq3 qq20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq36 := Cash.Proof.both _ _ _ _ _ _ _ qq6 qq35 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                            have qq37 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ u _ qq21 _ _ (@Cash.Proof.normAtom ℝ _ u) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) qq9)
                              (@Cash.Proof.ajs ℝ _ qq21 _)) (And.left (@Tune.bounds _ _ qqi2 _ _ _ t))
                            have qq38 := Cash.L.negD _ _ 6 qq34 (Cash.L.negD _ _ 5 qq36 (Cash.L.packD _ _ qq37))
                            have qq40 := fun (qq32 : Cash.L.D qq21 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq21) (@Cash.L.linkOne ℝ qq3 Cash.L.Rules.realLaw) qq33
                              (@Cash.Proof.azr ℝ _ _) _ 1 5 _ qq32 qq8 qq38 (@Cash.L.topD ℝ _ _) rfl
                            have qq42 := fun (qq26 : Cash.L.D qq22 6) => Cash.L.Product.conflict _ _ _ qq28 _ _ _ (Cash.L.refute _ _ qq31) (Cash.L.refute _ _ qq40) qq26 rfl
                            have qq43 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 p.C) (@Cash.Proof.normAtom ℝ qq3 u) qq28
                            have qq44 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre p.C 1 qq20) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq45 := @Cash.Proof.aj ℝ qq3 qq21 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre p.C 1 qq20))
                            have qq46 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 u) (Cash.Proof.normNeg _ _ _ qq43 qq44) qq45
                            have qq49 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg qq21) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have qq50 := @Cash.Proof.azl ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq22) 1 Cash.Proof.eps))
                            have qq51 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg qq21) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq52 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg qq22) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have qq53 := Cash.Proof.both _ _ _ _ _ _ _ qq51 qq52 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                            let qq58 := Cash.Proof.node qq23 qq5
                            have qq59 := @Cash.L.weaken ℝ _ qq22 1 3 rfl (Cash.L.refute _ _ qq42)
                            have qq60 := @Cash.Proof.ajs ℝ qq3 qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq21) 1 Cash.Proof.eps))
                            have qq61 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg qq4) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have qq62 := @Cash.Proof.azr ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq22) 1 Cash.Proof.eps))
                            have qq63 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq49 qq50) qq61 qq62
                            have qq64 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq4) (@Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq21)
                              (@Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq22) qq28 qq60 qq63
                            have qq65 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg qq4) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq66 := Cash.Proof.both _ _ _ _ _ _ _ qq53 qq65 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                            have qq68 := fun (qq57 : Cash.L.D qq58 3) => Cash.L.orClash _ _ _ _ qq64 qq59 (Cash.L.negD _ _ _ qq66 qq57)
                            have qq69 := @Cash.L.unpackD ℝ qq3 qq58 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq68)
                            have qq70 := @Cash.Proof.epsR ℝ qq3 (Cash.Proof.pre (Cash.L.Lg qq21) 1 Cash.Proof.eps)
                            have qq71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq70 (@Eq.refl Bool true)
                            have qq72 := @Cash.Proof.epsR ℝ qq3 (Cash.Proof.pre (Cash.L.Lg qq22) 1 Cash.Proof.eps)
                            have qq73 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq72 (@Eq.refl Bool true)
                            have qq74 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq21) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq22) 1 Cash.Proof.eps))
                            have qq75 := @Cash.Proof.epsR ℝ qq3 (Cash.Proof.pre (Cash.L.Lg qq4) 1 Cash.Proof.eps)
                            have qq76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq75 (@Eq.refl Bool true)
                            have qq77 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq21) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq22) 1 Cash.Proof.eps)))
                              (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq4) 1 Cash.Proof.eps))
                            have qq78 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq71 qq73 qq74) qq76 qq77
                            have qq81 := fun (qq1 : ¬u ≤ p.C * u) => have qq47 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq46 (Cash.Proof.negLE _ _ _ qq1) :); have qq48 := (Cash.L.negD _ _ 1
                              (@Cash.Proof.both ℝ _ qq21 _ _ qq22 _ _ _ qq35 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) (Cash.L.packD _ _ qq47) :); have qq55 := (fun (qq19 : Cash.L.D qq23 6) =>
                              Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq22) (@Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq21) qq25 (Cash.Proof.left0 _ _ _ _ _ qq49 qq50) _ _ 2 5
                              (Cash.L.refute _ _ qq42) (@Cash.L.topD ℝ qq3 qq21) qq48 (Cash.L.negD _ _ _ qq53 qq19) (@Eq.refl Bool true) :); have qq56 := (@Cash.L.unpackD ℝ qq3 qq23 Cash.Proof.Kind.gt (Cash.L.refute _ _ qq55) :);
                              have qq79 := (Cash.Proof.hadd _ _ _ _ _ qq56 (Cash.Proof.heqMul _ _ _ qq69 qq78) (@Cash.Proof.right0 ℝ _ _ _ qq23 _ _ qq53 (@Cash.Proof.azl ℝ _ _)) :);
                              have qq80 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq18 qq79 qq65 :); (Cash.Proof.hfalse qq80 :)
                            exact Classical.byContradiction qq81)
  have le : w ≤ w' := by (set_option backward.isDefEq.respectTransparency false in
                          rename_i qqi1 qqi2 _ _ _
                          have qq2 := @Cash.Rules.natNonneg ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) p.t.L
                          have qq7 := fun (qq1 : ¬w ≤ w') => have qq3 : (0 : ℝ) ≤ (Nat.cast p.t.L) := (qq2 :); have qq4 : (0 : ℝ) < (eps p) := ((And.left (@eps_pos _ _ qqi2 p)) :);
                            have qq5 : ((w + Nat.cast p.t.L * eps p) : ℝ) < w := ((not_le.mp qq1) :); (lt_irrefl _ (by linear_combination (mul_nonneg (sub_nonneg.mpr qq3) (le_of_lt (sub_pos.mpr qq4))) + qq5 : (0 : ℝ) < 0) :)
                          exact Classical.byContradiction qq7)
  have o : p.outer = p.v + p.t.L * (2*p.C*u) := by
    rw [outer,if_pos hmode,t.double]; ring
  have gap : p.outer ≤ w - p.g := by (set_option backward.isDefEq.respectTransparency false in
                                      rename_i qqi1 qqi2 _ _ _
                                      have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      have qq6 := And.left (And.right (@Tune.bounds _ _ qqi2 _ _ _ t))
                                      have qq7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
                                      have qq9 := And.right (And.right (@Tune.bounds _ _ qqi2 _ _ _ t))
                                      have qq24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                      have qq34 := fun (qq1 : ¬outer p ≤ w - p.g) => have qq3 : ((Nat.cast p.t.L) : ℝ) ≤ (2 * Nat.cast p.t.m) := ((And.right (And.right (mL p.t))) :);
                                        have qq4 : ((Nat.cast p.t.m) : ℝ) ≤ (Nat.cast p.t.L) := ((Lm p.t) :); have qq5 : (1 : ℝ) ≤ p.C := ((@abs _ _ qqi2 p) :); have qq8 : ((10000 * p.C) : ℝ) ≤ A := (qq6 :);
                                        have qq10 : (A : ℝ) ≤ u := ((And.left qq9) :); have qq11 : (p.g : ℝ) = (2 * u) := ((And.right qq9) :); have qq12 : (p.g : ℝ) = (2 * u) := ((And.right qq9) :);
                                        have qq13 : (1 : ℝ) ≤ (Nat.cast p.t.m) := ((And.left (mL p.t)) :); have qq14 : (1 : ℝ) ≤ p.C := ((@abs _ _ qqi2 p) :); have qq15 : ((10000 * p.C) : ℝ) ≤ A := (qq6 :);
                                        have qq16 : (A : ℝ) ≤ u := ((And.left qq9) :); have qq17 : (1 : ℝ) ≤ (Nat.cast p.t.m) := ((And.left (mL p.t)) :); have qq18 : ((Nat.cast p.t.m) : ℝ) ≤ (Nat.cast p.t.L) := ((Lm p.t) :);
                                        have qq19 : ((10000 * p.C) : ℝ) ≤ A := (qq6 :); have qq20 : (1 : ℝ) ≤ (Nat.cast p.t.m) := ((And.left (mL p.t)) :); have qq21 : ((Nat.cast p.t.m) : ℝ) ≤ (Nat.cast p.t.L) := ((Lm p.t) :);
                                        have qq22 : (A : ℝ) ≤ u := ((And.left qq9) :); have qq23 : ((w - p.g) : ℝ) < (outer p) := ((not_le.mp qq1) :); have qq25 : (p.v : ℝ) ≤ (w - Nat.cast p.t.L * (8 * p.C * u) + 1) := ((And.right v) :);
                                        have qq26 : (1 : ℝ) ≤ p.C := ((@abs _ _ qqi2 p) :); have qq27 : (1 : ℝ) ≤ (Nat.cast p.t.m) := ((And.left (mL p.t)) :); have qq28 : ((Nat.cast p.t.m) : ℝ) ≤ (Nat.cast p.t.L) := ((Lm p.t) :);
                                        have qq29 : (1 : ℝ) ≤ (Nat.cast p.t.m) := ((And.left (mL p.t)) :); have qq30 : (1 : ℝ) ≤ (Nat.cast p.t.m) := ((And.left (mL p.t)) :);
                                        have qq31 : ((Nat.cast p.t.m) : ℝ) ≤ (Nat.cast p.t.L) := ((Lm p.t) :); have qq32 : ((Nat.cast p.t.m) : ℝ) ≤ (Nat.cast p.t.L) := ((Lm p.t) :);
                                        (lt_irrefl _ (by linear_combination (1 / 2) * (mul_nonneg (sub_nonneg.mpr qq3) (sub_nonneg.mpr c)) + (mul_nonneg (sub_nonneg.mpr qq4) (le_of_lt (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
                                                           (mul_pos (by norm_num : (0 : ℝ) < 10000) (by norm_num : (0 : ℝ) < 1)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10000) (sub_nonneg.mpr qq5))) (add_nonneg (add_nonneg (sub_nonneg.mpr c)
                                                           (sub_nonneg.mpr qq8)) (sub_nonneg.mpr qq10))))) + (1 / 2) * o + (1 / 2) * qq12 + (mul_nonneg (sub_nonneg.mpr qq13) (le_of_lt (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
                                                           (mul_pos (by norm_num : (0 : ℝ) < 9999) (by norm_num : (0 : ℝ) < 1)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10000) (sub_nonneg.mpr qq14))) (add_nonneg (sub_nonneg.mpr qq15)
                                                           (sub_nonneg.mpr qq16))))) + 2 * (mul_nonneg (le_of_lt (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (add_nonneg (sub_nonneg.mpr qq17) (sub_nonneg.mpr qq18))))
                                                           (sub_nonneg.mpr qq19)) + 2 * (mul_nonneg (le_of_lt (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (add_nonneg (sub_nonneg.mpr qq20) (sub_nonneg.mpr qq21))))
                                                           (sub_nonneg.mpr qq22)) + (1 / 2) * qq23 + (1 / 2) * qq25 + 20000 * (mul_nonneg (sub_nonneg.mpr qq26) (le_of_lt (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (add_nonneg
                                                           (sub_nonneg.mpr qq27) (sub_nonneg.mpr qq28))))) + 20001 * qq29 + (5 / 2) * (mul_nonneg (le_of_lt (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (add_nonneg
                                                           (sub_nonneg.mpr qq30) (sub_nonneg.mpr qq31)))) (sub_nonneg.mpr c)) + 20000 * qq32 : (0 : ℝ) < 0) :)
                                      exact Classical.byContradiction qq34)
  have lo : W ≤ w := by (set_option backward.isDefEq.respectTransparency false in
                         rename_i qqi1 qqi2 _ _ _
                         have qq4 := And.right (And.right (@Tune.bounds _ _ qqi2 _ _ _ t))
                         have qq6 := And.left (And.right (@Tune.bounds _ _ qqi2 _ _ _ t))
                         have qq7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
                         have qq14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         have qq18 := fun (qq1 : ¬W ≤ w) => have qq2 : (1 : ℝ) ≤ (Nat.cast p.t.m) := ((And.left (mL p.t)) :); have qq3 : ((Nat.cast p.t.m) : ℝ) ≤ (Nat.cast p.t.L) := ((Lm p.t) :);
                           have qq5 : (A : ℝ) ≤ u := ((And.left qq4) :); have qq8 : ((10000 * p.C) : ℝ) ≤ A := (qq6 :); have qq9 : (1 : ℝ) ≤ p.C := ((@abs _ _ qqi2 p) :); have qq10 : (w : ℝ) < W := ((not_le.mp qq1) :);
                           have qq11 : (A : ℝ) ≤ u := ((And.left qq4) :); have qq12 : ((10000 * p.C) : ℝ) ≤ A := (qq6 :); have qq13 : (1 : ℝ) ≤ p.C := ((@abs _ _ qqi2 p) :); have qq15 : (p.g : ℝ) = (2 * u) := ((And.right qq4) :);
                           have qq16 : (p.g : ℝ) = (2 * u) := ((And.right qq4) :); (lt_irrefl _ (by linear_combination (mul_pos (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (add_nonneg (sub_nonneg.mpr qq2) (sub_nonneg.mpr qq3)))
                                                                                                      (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0 : ℝ) < 10000) (by norm_num : (0 : ℝ) < 1))
                                                                                                      (sub_nonneg.mpr c)) (add_nonneg (add_nonneg (sub_nonneg.mpr qq5) (sub_nonneg.mpr qq8)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10000)
                                                                                                      (sub_nonneg.mpr qq9))))) + (1 / 2) * gap + (-(1 / 2)) * o + (1 / 2) * qq10 + 2 * qq11 + 2 * qq12 + 20000 * qq13 + (1 / 2) * width + (-(1)) * qq16 : (0 : ℝ) < 0) :)
                         exact Classical.byContradiction qq18)
  have fit : exp w + exp p.outer ≤ exp w' := p.shift gap
  obtain ⟨Δ,n,k,m,x,e,b,hclip⟩ := advance r fit h hh
  have d : (w'-w)/p.t.L = p.eps := by
    unfold w'; rw [add_sub_cancel_left,mul_div_cancel_left₀ _ (by (set_option backward.isDefEq.respectTransparency false in
                                                                   rename_i qqi1 qqi2 _ _ _
                                                                   let qq3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                   have qq4 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 0⟩) rfl)
                                                                   have qq5 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have qq6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq3) qq5
                                                                   have qq7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Nat.cast p.t.m)) qq6 (@Cash.Proof.ajs ℝ _ _ _)
                                                                   have qq8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq7 (And.left (mL p.t))
                                                                   have qq9 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have qq10 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have qq11 := Cash.Proof.both _ _ _ _ _ _ _ qq9 qq10 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                                                   have qq12 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have qq13 := Cash.Proof.both _ _ _ _ _ _ _ qq5 qq12 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                                                   have qq14 := Cash.L.negD _ _ 6 qq13 (Cash.L.negD _ _ 5 qq11 (Cash.L.packD _ _ qq8))
                                                                   have qq16 := fun (qq2 : Cash.L.D (K := ℝ) (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (Cash.Proof.pre (Nat.cast p.t.m) (nat_lit 1) Cash.Proof.eps))
                                                                     (nat_lit 6)) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ qq3 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                                     (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _) _ 1 5 _ qq2 qq4 qq14 (@Cash.L.topD ℝ _ _) rfl
                                                                   have qq17 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have qq18 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have qq19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Nat.cast p.t.L)) qq18
                                                                   have qq20 := @Cash.Proof.azl ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps))
                                                                   have qq21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq3) qq19 qq20
                                                                   have qq23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Nat.cast p.t.L)) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                     (@Cash.Proof.normAtom ℝ qq3 (Nat.cast p.t.m)) qq10) (@Cash.Proof.ajs ℝ _ _ _)) (Lm p.t)
                                                                   have qq24 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ qq12 qq18 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) (Cash.L.packD _ _ qq23)
                                                                   have qq25 := @Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))
                                                                   have qq26 := @Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps))
                                                                   have qq27 := @Cash.Proof.azr ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))
                                                                   have qq28 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩)
                                                                     (⟨1, 0, 0⟩) rfl
                                                                   have qq29 := @Cash.Proof.azl ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                                                     (Nat.cast p.t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                                                   have qq30 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩)
                                                                     (⟨0, 1, 0⟩) rfl
                                                                   have qq31 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩)
                                                                     (⟨1, 0, 0⟩) rfl
                                                                   have qq32 := Cash.Proof.both _ _ _ _ _ _ _ qq30 qq31 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                                                   have qq33 := @Cash.L.topD ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                                                     (Nat.cast p.t.L) 1 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                                                     (Nat.cast p.t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps)))
                                                                   have qq35 := fun (qq1 : @Not (@Ne ℝ (Nat.cast p.t.L) 0)) => have qq22 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq21 (Classical.byContradiction qq1) :);
                                                                     (Cash.L.OrderBox.conflict _ _ _ _ _ _ qq25 qq26 (Cash.Proof.left1 _ _ _ _ _ qq17 qq27) (Cash.Proof.left0 _ _ _ _ _ qq28 qq29) _ 4 6 7 (Cash.L.refute _ _ qq16)
                                                                        (Cash.L.negD _ _ 4 qq17 (Cash.L.packD _ _ qq22)) qq24 (Cash.L.negD _ _ _ qq32 qq33) (@Eq.refl Bool true) :)
                                                                   exact Classical.byContradiction qq35))]
  have i : (w-p.v)/p.t.L ≤ 8*p.C*u :=
    (div_le_iff₀' (by (set_option backward.isDefEq.respectTransparency false in
                       rename_i qqi1 qqi2 _ _ _
                       let qq3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                       have qq4 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 0⟩) rfl)
                       have qq5 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have qq6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq3) qq5
                       have qq7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Nat.cast p.t.m)) qq6 (@Cash.Proof.ajs ℝ _ _ _)
                       have qq8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq7 (And.left (mL p.t))
                       have qq9 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have qq10 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have qq11 := Cash.Proof.both _ _ _ _ _ _ _ qq9 qq10 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                       have qq12 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have qq13 := Cash.Proof.both _ _ _ _ _ _ _ qq5 qq12 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                       have qq14 := Cash.L.negD _ _ 6 qq13 (Cash.L.negD _ _ 5 qq11 (Cash.L.packD _ _ qq8))
                       have qq16 := fun (qq2 : Cash.L.D (K := ℝ) (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (Cash.Proof.pre (Nat.cast p.t.m) (nat_lit 1) Cash.Proof.eps)) (nat_lit 6)) =>
                         Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ qq3 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
                         (@Cash.Proof.azr ℝ _ _) _ 1 5 _ qq2 qq4 qq14 (@Cash.L.topD ℝ _ _) rfl
                       have qq17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ qq3 Cash.Proof.z))
                         (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ qq3 p.t.L)
                       have qq18 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have qq19 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have qq20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Nat.cast p.t.L)) qq19
                       have qq21 := @Cash.Proof.azl ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps))
                       have qq22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq3) qq20 qq21
                       have qq25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Nat.cast p.t.L)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3
                         (Nat.cast p.t.m)) qq10) (@Cash.Proof.ajs ℝ _ _ _)) (Lm p.t)
                       have qq26 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ qq12 qq19 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) (Cash.L.packD _ _ qq25)
                       have qq27 := @Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))
                       have qq28 := @Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps))
                       have qq29 := @Cash.Proof.azr ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))
                       have qq30 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have qq31 := @Cash.Proof.azl ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                       have qq32 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have qq33 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have qq34 := Cash.Proof.both _ _ _ _ _ _ _ qq32 qq33 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                       have qq35 := @Cash.L.topD ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                         (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps)))
                       have qq37 := fun (qq1 : @Not (@LT.lt ℝ _ 0 (Nat.cast p.t.L))) => have qq23 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq22 (Cash.Proof.negLT _ _ _ qq1) :); have qq24 := (Cash.L.intersect _ 5 6
                         (Cash.L.packD _ _ qq17) (Cash.L.negD _ _ 5 qq18 (Cash.L.packD _ _ qq23)) :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ qq27 qq28 (Cash.Proof.left1 _ _ _ _ _ qq18 qq29) (Cash.Proof.left0 _ _ _ _ _ qq30 qq31) _ _ 6 7
                                                                                                         (Cash.L.refute _ _ qq16) qq24 qq26 (Cash.L.negD _ _ _ qq34 qq35) (@Eq.refl Bool true) :)
                       exact Classical.byContradiction qq37))).mpr (by (set_option backward.isDefEq.respectTransparency false in
                                                                        rename_i qqi1 qqi2 _ _ _
                                                                        have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                                                        have qq6 := fun (qq1 : ¬w - p.v ≤ Nat.cast p.t.L * (8 * p.C * u)) => have qq3 : ((w - Nat.cast p.t.L * (8 * p.C * u)) : ℝ) ≤ p.v := ((And.left v) :);
                                                                          have qq4 : ((Nat.cast p.t.L * (8 * p.C * u)) : ℝ) < (w - p.v) := ((not_le.mp qq1) :); (lt_irrefl _ (by linear_combination qq3 + qq4 : (0 : ℝ) < 0) :)
                                                                        exact Classical.byContradiction qq6))
  have j : p.g/p.t.L ≤ 2*u := by (set_option backward.isDefEq.respectTransparency false in
                                  rename_i qqi1 qqi2 _ _ _
                                  let qq2 : ℝ := Nat.cast p.t.L
                                  have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                  let qq5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                  let qq6 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log qq2) 1 Cash.Proof.eps)
                                  have qq7 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 0⟩) rfl)
                                  let qq9 := Cash.Proof.pre qq2 1 Cash.Proof.eps
                                  have qq11 := @Cash.Proof.cLeaf ℝ qq5 qq9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have qq12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq2) qq11
                                  have qq13 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq9)
                                  have qq14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq5) qq12 qq13
                                  let qq17 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq9
                                  have qq18 := And.left (And.right (@Cash.Rules.inv_rule ℝ qq5 qq2))
                                  let qq20 := Cash.Proof.pre qq2⁻¹ 1 Cash.Proof.eps
                                  have qq21 := @Cash.Proof.cLeaf ℝ qq5 qq20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have qq22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq5 (qq2⁻¹)) qq21
                                  have qq23 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq20)
                                  have qq24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq5) qq22 qq23
                                  let qq28 := Cash.Proof.pre p.g 1 Cash.Proof.eps
                                  let qq29 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq28
                                  let qq30 := Cash.Proof.pre u 1 Cash.Proof.eps
                                  let qq31 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq30
                                  have qq32 := @Cash.Proof.cLeaf ℝ qq5 qq30 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                  have qq33 := Cash.Proof.left1 _ _ _ _ _ qq32 (@Cash.Proof.azr ℝ qq5 qq29)
                                  have qq34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq30) rfl
                                  let qq36 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq30
                                  have qq37 := @Cash.Proof.cLeaf ℝ qq5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have qq38 := Cash.Proof.left0 _ _ _ _ _ qq37 (@Cash.Proof.azl ℝ qq5 qq36)
                                  have qq39 := @Cash.Proof.cLeaf ℝ qq5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have qq40 := @Cash.Proof.cLeaf ℝ qq5 qq30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have qq41 := Cash.Proof.both _ _ _ _ _ _ _ qq39 qq40 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                  have qq42 := @Cash.Proof.cLeaf ℝ qq5 qq30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have qq43 := Cash.Proof.both _ _ _ _ _ _ _ qq37 qq42 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                  have qq44 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ u _ qq36 _ _ (@Cash.Proof.normAtom ℝ _ u) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) qq39)
                                    (@Cash.Proof.ajs ℝ _ qq36 _)) (And.left (@Tune.bounds _ _ qqi2 _ _ _ t))
                                  have qq45 := Cash.L.negD _ _ 6 qq41 (Cash.L.negD _ _ 5 qq43 (Cash.L.packD _ _ qq44))
                                  have qq47 := fun (qq35 : Cash.L.D qq36 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq36) (@Cash.L.linkOne ℝ qq5 Cash.L.Rules.realLaw) qq38
                                    (@Cash.Proof.azr ℝ _ _) _ 1 5 _ qq35 qq7 qq45 (@Cash.L.topD ℝ _ _) rfl
                                  have qq48 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq5 (⟨2, 0, 0⟩) rfl) qq34 (Cash.L.refute _ _ qq47)
                                  have qq49 := @Cash.Proof.cLeaf ℝ qq5 qq28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have qq50 := @Cash.Proof.cLeaf ℝ qq5 qq30 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                  have qq51 := Cash.Proof.both _ _ _ _ _ _ _ qq49 qq50 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                  have qq52 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 qq30) rfl
                                  have qq53 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq5 2) (@Cash.Proof.normAtom ℝ qq5 u) qq52
                                  have qq54 := @Cash.Proof.cLeaf ℝ qq5 qq28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have qq55 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq5 p.g) qq54
                                  have qq56 := @Cash.Proof.ajs ℝ qq5 qq31 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq28)
                                  have qq57 := And.right (And.right (@Tune.bounds _ _ qqi2 _ _ _ t))
                                  have qq58 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq53 qq55 qq56) (And.right qq57)
                                  have qq59 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg qq31) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  let qq60 := Cash.Proof.pre (Cash.L.Lg qq29) 1 Cash.Proof.eps
                                  have qq61 := @Cash.Proof.azr ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq60)
                                  let qq62 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq31) 1 Cash.Proof.eps)
                                  let qq63 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq60) qq62
                                  have qq65 := fun (qq27 : Cash.L.D qq29 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq29) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq31) qq33
                                    (Cash.Proof.left1 _ _ _ _ _ qq59 qq61) _ _ 4 _ qq27 qq48 (Cash.L.negD _ _ 4 qq51 (Cash.L.packD _ _ qq58)) (@Cash.L.topD ℝ qq5 qq63) (@Eq.refl Bool true)
                                  let qq67 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.g 1 qq20)
                                  have qq68 := Cash.Proof.left1 _ _ _ _ _ qq32 (@Cash.Proof.azr ℝ qq5 qq67)
                                  have qq69 := Cash.Proof.preL p.g _ _ _ 1 (@Cash.Proof.epsL ℝ qq5 qq20)
                                  have qq70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq69 rfl
                                  have qq71 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 p.g) (@Cash.Proof.normAtom ℝ qq5 (qq2⁻¹)) qq70
                                  have qq72 := Eq.trans (@Cash.Rules.div_rule ℝ qq5 p.g qq2) qq71
                                  have qq73 := @Cash.Proof.aj ℝ qq5 qq67 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq30)
                                  have qq74 := Cash.Proof.normSub _ _ _ _ _ qq72 (Cash.Proof.normNeg _ _ _ qq53 qq50) qq73
                                  have qq83 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq5) (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                  have qq84 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq2) qq83 (@Cash.Proof.azr ℝ qq5 qq17)
                                  have qq94 := @Cash.Proof.cLeaf ℝ qq5 qq9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have qq95 := Cash.Proof.both _ _ _ _ _ _ _ qq39 qq94 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                  have qq102 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (log qq2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have qq103 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq5 (log qq2)) qq102
                                  have qq104 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (log qq2⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have qq105 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq5 (log qq2⁻¹)) qq104
                                  have qq106 := @Cash.Proof.ajs ℝ qq5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log qq2) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log qq2⁻¹) 1 Cash.Proof.eps))
                                  have qq107 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq103 qq105 qq106) (And.right (And.right (Cash.L.Rules.inv qq2)))
                                  have qq108 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (log qq2) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have qq109 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (log qq2⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have qq110 := Cash.Proof.both _ _ _ _ _ _ _ qq109 qq108 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                  have qq111 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log qq2⁻¹) 1 Cash.Proof.eps)) qq6) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 qq110 (Cash.L.packD _ _ qq107))
                                  have qq112 := @Cash.Proof.epsR ℝ qq5 (Cash.Proof.pre (log qq2) 1 Cash.Proof.eps)
                                  have qq113 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq112 rfl
                                  have qq114 := @Cash.Proof.epsR ℝ qq5 (Cash.Proof.pre (log qq2⁻¹) 1 Cash.Proof.eps)
                                  have qq115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq114 (@Eq.refl Bool true)
                                  have qq116 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log qq2⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log qq2) 1 Cash.Proof.eps))
                                  have qq117 := Cash.Proof.heqMul _ _ _ qq111 (Cash.Proof.mulL _ _ _ _ _ _ qq115 qq113 qq116)
                                  have qq119 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq5 (⟨2, 0, 0⟩) rfl) qq34 (@Cash.L.topD ℝ qq5 qq36)
                                  have qq121 := fun (qq118 : Cash.L.D qq63 3) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq29) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq31) qq33
                                    (Cash.Proof.left1 _ _ _ _ _ qq59 qq61) _ _ 4 _ (@Cash.L.topD ℝ qq5 qq29) qq119 (Cash.L.negD _ _ 4 qq51 (Cash.L.packD _ _ qq58)) qq118 rfl
                                  have qq122 := @Cash.L.unpackD ℝ qq5 qq63 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq121)
                                  have qq123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq60) rfl
                                  have qq124 := @Cash.Proof.epsR ℝ qq5 (Cash.Proof.pre (Cash.L.Lg qq31) 1 Cash.Proof.eps)
                                  have qq125 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq124 (@Eq.refl Bool true)
                                  have qq126 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq60) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq31) 1 Cash.Proof.eps))
                                  have qq127 := Cash.Proof.heqMul _ _ _ qq122 (Cash.Proof.mulL _ _ _ _ _ _ qq123 qq125 qq126)
                                  have qq128 := Cash.Proof.hadd _ _ _ _ _ qq117 qq127 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                  let qq130 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq67) 1 Cash.Proof.eps)
                                  let qq131 := Cash.Proof.node (Cash.Proof.node qq130 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq60)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log qq2⁻¹) 1 Cash.Proof.eps))
                                  have qq132 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ qq2 qq2 qq17 _ (@Cash.Proof.normAtom ℝ qq5 qq2) (@Cash.Proof.normAtom ℝ qq5 qq2) (@Cash.Proof.normAtom ℝ qq5 (qq2⁻¹)))
                                    (@Cash.Proof.normAtom ℝ qq5 (log qq2⁻¹))
                                  have qq133 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq60) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log qq2⁻¹) 1 Cash.Proof.eps))
                                  have qq134 := @Cash.Proof.cLeaf ℝ qq5 qq60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have qq135 := Cash.Proof.left1 _ _ _ _ _ qq134 (@Cash.Proof.azr ℝ qq5 qq130)
                                  have qq136 := Cash.Proof.both _ _ _ _ _ _ _ qq135 qq109 (@Cash.Proof.azr ℝ qq5 qq130)
                                  have qq137 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq29) qq132 (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq67) qq70 qq133 qq136
                                  have qq141 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq60) rfl
                                  have qq142 := @Cash.Proof.epsR ℝ qq5 (Cash.Proof.pre (Cash.L.Lg qq67) 1 Cash.Proof.eps)
                                  have qq143 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq142 (@Eq.refl Bool true)
                                  have qq144 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq67) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq60)
                                  have qq145 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq114 rfl
                                  have qq146 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq67) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq60)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                    (Cash.Proof.pre (log qq2⁻¹) 1 Cash.Proof.eps))
                                  have qq147 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq143 qq141 qq144) qq145 qq146
                                  let qq149 := Cash.Proof.node qq130 qq62
                                  have qq154 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log qq2) 1 Cash.Proof.eps))
                                  have qq155 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg qq31) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have qq156 := @Cash.Proof.azr ℝ qq5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log qq2) 1 Cash.Proof.eps))
                                  have qq157 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq109 qq154) qq155 qq156
                                  have qq160 := fun (qq1 : ¬p.g / qq2 ≤ 2 * u) => have qq75 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq74 (Cash.Proof.negLE _ _ _ qq1) :); have qq77 := (fun (qq66 : Cash.L.D qq67 6) =>
                                    Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq67) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq31) qq68 (@Cash.Proof.left1 ℝ _ _ qq62 _ _ _ qq59
                                    (@Cash.Proof.azr ℝ _ _)) _ _ 1 _ qq66 qq48 (Cash.L.packD _ _ qq75) (@Cash.L.topD ℝ _ _) rfl :); have qq79 := (fun (qq26 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ qq20) 6) => Cash.L.Product.conflict _ _ _
                                    (@Cash.Proof.mLeaf ℝ _ _ qq20 _ _ _ _ (@Cash.Proof.preL ℝ _ _ _ qq20 qq20 1 (@Cash.Proof.epsL ℝ _ qq20)) rfl) _ _ _ (Cash.L.refute _ _ qq65) qq26 (Cash.L.refute _ _ qq77) rfl :); have qq81 := (fun
                                    (qq19 : qq2⁻¹ ≤ 0) => have qq25 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq24 qq19 :); have qq80 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ qq25) (Cash.L.negD _ _ _ qq21
                                    (Cash.L.refute _ _ qq79)) :); (Cash.L.botD _ qq80 :) :); have qq88 := (fun (qq16 : Cash.L.D qq17 6) => have qq87 := (fun (qq82 : 0 < qq2) =>
                                    have qq85 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq84 qq82 :); have qq86 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ qq85) qq16 :); (Cash.L.botD _ qq86 :) :); (Or.elim qq18 qq81 qq87 :) :);
                                    have qq89 := (@Cash.L.weaken ℝ _ qq17 1 3 rfl (Cash.L.refute _ _ qq88) :); have qq91 := (fun (qq10 : qq2 = 0) => have qq15 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq14 qq10 :);
                                    have qq90 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ qq15) (Cash.L.negD _ _ _ qq11 qq89) :); (Cash.L.botD _ qq90 :) :); have qq98 := (fun (qq8 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf
                                    ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq9)) 1) => have qq97 := (fun (qq92 : 1 ≤ qq2) => have qq93 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq2 _ qq17 _ _
                                    (@Cash.Proof.normAtom ℝ qq5 qq2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) qq39) (@Cash.Proof.ajs ℝ _ qq17 _)) qq92 :); have qq96 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ qq93)
                                    (Cash.L.negD _ _ _ qq95 qq8) :); (Cash.L.botD _ qq96 :) :); (Or.elim (Cash.L.Rules.natGap p.t.L) qq91 qq97 :) :); have qq100 := (fun (qq4 : Cash.L.D qq6 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                    (@Cash.L.linkGiven ℝ _ _ qq2 _ qq6 (@Cash.Proof.normAtom ℝ _ qq2) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.L.linkOne ℝ qq5 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                    (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ qq5 qq6) _ 1 5 _ (@Cash.L.topD ℝ _ _) qq7 (Cash.L.negD _ _ _ qq95 (Cash.L.refute _ _ qq98)) qq4 rfl :);
                                    have qq101 := (@Cash.L.unpackD ℝ qq5 qq6 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq100) :); have qq138 := (@Cash.L.weaken ℝ _ qq67 1 3 rfl (Cash.L.refute _ _ qq77) :); have qq139 := (fun
                                    (qq129 : Cash.L.D qq131 3) => Cash.L.orClash _ _ _ _ qq137 qq138 qq129 :); have qq140 := (@Cash.L.unpackD ℝ qq5 qq131 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq139) :); have qq151 := (fun
                                    (qq148 : Cash.L.D qq149 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq67) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq31) qq68
                                    (@Cash.Proof.left1 ℝ _ qq130 qq62 _ _ qq130 qq59 (@Cash.Proof.azr ℝ qq5 qq130)) _ _ 1 _ (@Cash.L.topD ℝ qq5 qq67) qq48 (Cash.L.packD _ _ qq75) qq148 rfl :);
                                    have qq152 := (@Cash.L.unpackD ℝ qq5 qq149 Cash.Proof.Kind.gt (Cash.L.refute _ _ qq151) :); have qq153 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq140 qq147) qq152
                                    (@Cash.Proof.both ℝ _ _ _ qq130 qq62 _ _ _ (@Cash.Proof.left0 ℝ _ _ _ qq130 _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ qq62)
                                    (@Cash.Proof.aj ℝ _ _ _)) :); have qq158 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ qq128 qq153 (Cash.Proof.both _ _ _ _ _ _ _ qq134 qq157 qq154) :);
                                    have qq159 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq101 qq158 qq102 :); (Cash.Proof.hfalse qq159 :)
                                  exact Classical.byContradiction qq160)
  rw [d] at e
  have cap : Δ ≤ h.d + 2*p.eps := by (set_option backward.isDefEq.respectTransparency false in
                                      rename_i qqi1 qqi2 _ _ _
                                      have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      have qq6 := fun (qq1 : ¬Δ ≤ h.d + 2 * eps p) => have qq3 : ((-eps p) : ℝ) ≤ k.d := ((floor _ le _ (@rfl ℕ p.t.m) _ m) :); have qq4 : ((h.d + 2 * eps p) : ℝ) < Δ := ((not_le.mp qq1) :);
                                        (lt_irrefl _ (by linear_combination qq3 + qq4 + e : (0 : ℝ) < 0) :)
                                      exact Classical.byContradiction qq6)
  obtain ⟨z,a,f,cost⟩ := hclip big
  refine ⟨_,lo.trans le,k,m,_,width,z,a,Δ,n,by (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qqi1 qqi2 _ _ _
                                                have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
                                                have qq7 := fun (qq1 : ¬Δ ≤ h.d + rexp (-u)) => have qq2 : (0 : ℝ) < (eps p) := ((And.left (@eps_pos _ _ qqi2 p)) :); have qq3 : ((h.d + rexp (-u)) : ℝ) < Δ := ((not_le.mp qq1) :);
                                                  have qq5 : ((20 * eps p) : ℝ) ≤ (rexp (-u)) := ((@Tune.tiny _ _ qqi2 _ _ _ t) :); (lt_irrefl _ (by linear_combination qq2 + (1 / 18) * qq3 + (1 / 18) * qq5 + (1 / 18) * cap : (0 : ℝ) < 0) :)
                                                exact Classical.byContradiction qq7),
    by (set_option backward.isDefEq.respectTransparency false in
        rename_i qqi1 qqi2 _ _ _
        have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
        have qq7 := fun (qq1 : ¬k.d ≤ h.d - Δ + rexp (-u)) => have qq2 : (0 : ℝ) < (eps p) := ((And.left (@eps_pos _ _ qqi2 p)) :); have qq4 : ((20 * eps p) : ℝ) ≤ (rexp (-u)) := ((@Tune.tiny _ _ qqi2 _ _ _ t) :);
          have qq5 : ((h.d - Δ + rexp (-u)) : ℝ) < k.d := ((not_le.mp qq1) :); (lt_irrefl _ (by linear_combination qq2 + (1 / 19) * qq4 + (1 / 19) * qq5 + (1 / 19) * e : (0 : ℝ) < 0) :)
        exact Classical.byContradiction qq7),?_,by (set_option backward.isDefEq.respectTransparency false in
                                                    rename_i qqi1 qqi2 _ _ _
                                                    have qq5 := fun (qq1 : ¬k.x ≤ h.x + rexp (-u) * (1 + Δ)) => have qq2 : ((h.x + rexp (-u) * (1 + Δ)) : ℝ) < k.x := ((not_le.mp qq1) :);
                                                      have qq3 : ((feeFor p Δ) : ℝ) ≤ (rexp (-u) * (1 + Δ)) := ((@Tune.soft_fee _ _ qqi2 _ _ _ t hmode _ n) :); (lt_irrefl _ (by linear_combination x + qq2 + qq3 : (0 : ℝ) < 0) :)
                                                    exact Classical.byContradiction qq5),
    by (set_option backward.isDefEq.respectTransparency false in
        rename_i qqi1 qqi2 _ _ _
        have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
        have qq7 := fun (qq1 : ¬z.d ≤ Δ + rexp (-u)) => have qq2 : (0 : ℝ) < (eps p) := ((And.left (@eps_pos _ _ qqi2 p)) :); have qq3 : ((Δ + rexp (-u)) : ℝ) < z.d := ((not_le.mp qq1) :);
          have qq5 : ((20 * eps p) : ℝ) ≤ (rexp (-u)) := ((@Tune.tiny _ _ qqi2 _ _ _ t) :); (lt_irrefl _ (by linear_combination qq2 + (1 / 4) * qq3 + (1 / 4) * qq5 + (1 / 4) * f : (0 : ℝ) < 0) :)
        exact Classical.byContradiction qq7),cost.trans (add_le_add le_rfl ?_)⟩
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 qqi2 _ _ _
     have qq3 := And.right (And.right (@Tune.bounds _ _ qqi2 _ _ _ t))
     have qq5 := And.left (And.right (@Tune.bounds _ _ qqi2 _ _ _ t))
     have qq6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
     have qq15 := fun (qq1 : ¬k.d ≤ A * u) => have qq2 : ((eps p) : ℝ) ≤ 1 := ((And.right (@eps_pos _ _ qqi2 p)) :); have qq4 : (A : ℝ) ≤ u := ((And.left qq3) :); have qq7 : ((10000 * p.C) : ℝ) ≤ A := (qq5 :);
       have qq8 : (1 : ℝ) ≤ p.C := ((@abs _ _ qqi2 p) :); have qq9 : ((10000 * p.C) : ℝ) ≤ A := (qq5 :); have qq10 : ((A * u) : ℝ) < k.d := ((not_le.mp qq1) :); have qq11 : (A : ℝ) ≤ u := ((And.left qq3) :);
       have qq12 : ((10000 * p.C) : ℝ) ≤ A := (qq5 :); have qq13 : (1 : ℝ) ≤ p.C := ((@abs _ _ qqi2 p) :);
       (lt_irrefl _ (by linear_combination qq2 + (1 / 13) * (mul_nonneg (le_of_lt (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0 : ℝ) < 10000) (by norm_num : (0 : ℝ) < 1)) (sub_nonneg.mpr qq4)) (add_nonneg
                          (sub_nonneg.mpr qq7) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10000) (sub_nonneg.mpr qq8)))))
                          (sub_nonneg.mpr qq9)) + (1 / 13) * qq10 + (9992 / 13) * qq11 + (1 / 13) * d + (9992 / 13) * c + (1 / 13) * b + (9992 / 13) * qq12 + (99920000 / 13) * qq13 + (1 / 13) * i : (0 : ℝ) < 0) :)
     exact Classical.byContradiction qq15)
  · have rent : (w - (p.v-p.g))/p.t.L + z.d - h.d ≤ 30*p.C*u := by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qqi1 qqi2 _ _ _
       have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 28)
       have qq4 := And.left (And.right (@Tune.bounds _ _ qqi2 _ _ _ t))
       have qq5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
       have qq7 := And.right (And.right (@Tune.bounds _ _ qqi2 _ _ _ t))
       have qq12 := fun (qq1 : ¬(w - (p.v - p.g)) / Nat.cast p.t.L + z.d - h.d ≤ 30 * p.C * u) => have qq3 : ((eps p) : ℝ) ≤ 1 := ((And.right (@eps_pos _ _ qqi2 p)) :); have qq6 : ((10000 * p.C) : ℝ) ≤ A := (qq4 :);
         have qq8 : (A : ℝ) ≤ u := ((And.left qq7) :); have qq9 : ((30 * p.C * u) : ℝ) < ((w - (p.v - p.g)) / Nat.cast p.t.L + z.d - h.d) := ((not_le.mp qq1) :); have qq10 : (1 : ℝ) ≤ p.C := ((@abs _ _ qqi2 p) :);
         (lt_irrefl _ (by linear_combination qq3 + (10 / 9) * qq6 + (1 / 18) * i + (10 / 9) * qq8 + (1 / 18) * j + (1 / 18) * f + (1 / 18) * qq9 + (11 / 9) * c + (100000 / 9) * qq10 + (1 / 18) * cap : (0 : ℝ) < 0) :)
       exact Classical.byContradiction qq12)
    apply (mul_le_mul_of_nonneg_left rent (by (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qqi1 qqi2 _ _ _
                                               let qq2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                               have qq3 := @Cash.Proof.certify _ qq2 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (Protocols.rate p.t))
                                               have qq4 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (Wing.q p.t) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have qq5 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (Wing.q p.t) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have qq6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 (Wing.q p.t)) qq5
                                               have qq7 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Wing.q p.t) 1 Cash.Proof.eps))
                                               have qq8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq2) qq6 qq7
                                               have qq11 := fun (qq1 : ¬0 ≤ Wing.q p.t) => have qq9 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq8 (Cash.Proof.negLE _ _ _ qq1) :); have qq10 := (Cash.L.intersect _ 1 2
                                                 (Cash.L.packD _ _ qq3) (Cash.L.negD _ _ 1 qq4 (Cash.L.packD _ _ qq9)) :); (Cash.L.botD _ qq10 :)
                                               exact Classical.byContradiction qq11))).trans
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 qqi2 _ _ _
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 28)
     let qq3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have qq4 := @Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)
     have qq5 := @Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
     have qq6 := @Cash.Proof.epsL ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have qq7 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨125000, 0, 0⟩) qq6 rfl
     have qq8 := @Cash.Proof.epsL ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have qq9 := Cash.Proof.mLeaf _ _ _ (⟨198121, 0, 0⟩) (⟨1, 0, 0⟩) (⟨198121, 0, 0⟩) qq8 rfl
     have qq10 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 125000, 0⟩) (⟨125000, 0, 0⟩) rfl
     have qq11 := @Cash.Proof.azl ℝ qq3 (Cash.Proof.leaf ⟨198121, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq12 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ qq4 qq5 (@Cash.Proof.hpos ℝ qq3 (⟨3, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq3 (⟨2, 0, 0⟩) rfl) qq7 qq9 (Cash.Proof.left0 _ _ _ _ _ qq10 qq11) (@Eq.refl Bool true)
     have qq13 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨198121, 0, 0⟩) (⟨0, 198121, 0⟩) rfl
     have qq14 := Cash.Proof.both _ _ _ _ _ _ _ qq10 qq13 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq15 := @Cash.Proof.epsR ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have qq16 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 124999⟩) (⟨1, 0, 0⟩) qq15 rfl
     have qq17 := @Cash.Proof.epsR ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have qq18 := Cash.Proof.mLeaf _ _ _ (⟨0, 198121, 0⟩) (⟨1, 0, 124999⟩) (⟨0, 198121, 124999⟩) qq17 rfl
     have qq19 := Cash.Proof.mulL _ _ _ _ _ _ qq16 qq18 (@Cash.Proof.aj ℝ _ _ _)
     have qq20 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 124999⟩) rfl) qq19 (Cash.L.negD _ _ 1 qq14 (Cash.L.packD _ _ qq12))
     have qq21 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq22 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 198121, 124999⟩) (⟨198121, 0, 124999⟩) rfl
     have qq23 := Cash.Proof.both _ _ _ _ _ _ _ qq21 qq22 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq24 := @Cash.L.unpackD ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨198121, 0, 124999⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ qq23 qq20)
     have qq25 := @Cash.Proof.hpos ℝ qq3 (⟨100000000, 0, 69314718⟩) rfl
     have qq26 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq27 := @Cash.Proof.azr ℝ qq3 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
     have qq28 := Cash.L.log2Upper _ _ qq5 (Cash.Proof.left1 _ _ _ _ _ qq26 qq27)
     have qq29 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
     have qq30 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) qq17 rfl
     have qq31 := Cash.Proof.mulL _ _ _ _ _ _ qq29 qq30 (@Cash.Proof.aj ℝ _ _ _)
     have qq32 := Cash.L.posScaleD _ _ _ 1 qq25 qq31 (Cash.L.packD _ _ qq28)
     have qq33 := @Cash.L.unpackD ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq32
     have qq34 := @Cash.Proof.hpos ℝ qq3 (⟨184693606452292529084501547, 0, 520831249999999999⟩) rfl
     have qq35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨184693606452292529084501547, 0, 520831249999999999⟩) (⟨184693606452292529084501547, 0, 520831249999999999⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
     have qq36 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨184693606452292529084501547, 0, 520831249999999999⟩) (⟨0, 2664565464837165813, 5208312499⟩) qq17 rfl
     have qq37 := Cash.Proof.mulL _ _ _ _ _ _ qq35 qq36 (@Cash.Proof.aj ℝ _ _ _)
     let qq39 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre A 1 Cash.Proof.eps)
     let qq40 := Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps
     let qq41 := Cash.Proof.pre p.C 1 Cash.Proof.eps
     let qq42 := Cash.Proof.leaf ⟨10000, 0, 0⟩ qq41
     let qq43 := Cash.Proof.pre (Cash.L.Lg qq42) 1 Cash.Proof.eps
     let qq44 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq43
     let qq45 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq40) qq44
     have qq46 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre A 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq47 := Cash.Proof.left0 _ _ _ _ _ qq46 (@Cash.Proof.azl ℝ qq3 qq42)
     have qq48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq41) rfl
     let qq50 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq41
     have qq51 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq52 := Cash.Proof.left0 _ _ _ _ _ qq51 (@Cash.Proof.azl ℝ qq3 qq50)
     have qq53 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 0⟩) rfl)
     have qq54 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq55 := @Cash.Proof.cLeaf ℝ qq3 qq41 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq56 := Cash.Proof.both _ _ _ _ _ _ _ qq54 qq55 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq57 := @Cash.Proof.cLeaf ℝ qq3 qq41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq58 := Cash.Proof.both _ _ _ _ _ _ _ qq51 qq57 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq59 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ qq50 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) qq54) (@Cash.Proof.ajs ℝ _ qq50 _)) (@abs _ _ qqi2 p)
     have qq60 := Cash.L.negD _ _ 6 qq56 (Cash.L.negD _ _ 5 qq58 (Cash.L.packD _ _ qq59))
     have qq62 := fun (qq49 : Cash.L.D qq50 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq50) (@Cash.L.linkOne ℝ qq3 Cash.L.Rules.realLaw) qq52 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ qq49 qq53 qq60
       (@Cash.L.topD ℝ _ _) rfl
     have qq63 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq3 (⟨10000, 0, 0⟩) rfl) qq48 (Cash.L.refute _ _ qq62)
     have qq64 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre A 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq65 := @Cash.Proof.cLeaf ℝ qq3 qq41 (⟨0, 10000, 0⟩) (⟨10000, 0, 0⟩) rfl
     have qq66 := Cash.Proof.both _ _ _ _ _ _ _ qq64 qq65 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq67 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq41) rfl
     have qq68 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq3 10000) (@Cash.Proof.normAtom ℝ qq3 p.C) qq67
     have qq69 := @Cash.Proof.cLeaf ℝ qq3 qq41 (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) rfl
     have qq70 := @Cash.Proof.aj ℝ qq3 qq39 (Cash.Proof.leaf ⟨0, 10000, 0⟩ qq41)
     have qq71 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 A) (Cash.Proof.normNeg _ _ _ qq68 qq69) qq70
     have qq72 := And.left (And.right (@Tune.bounds _ _ qqi2 _ _ _ t))
     have qq73 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq71 qq72
     have qq74 := @Cash.Proof.cLeaf ℝ qq3 qq40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let qq75 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq43
     have qq76 := Cash.Proof.left0 _ _ _ _ _ qq74 (@Cash.Proof.azl ℝ qq3 qq75)
     have qq77 := @Cash.Proof.cLeaf ℝ qq3 qq40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq78 := @Cash.Proof.cLeaf ℝ qq3 qq43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq79 := Cash.Proof.both _ _ _ _ _ _ _ qq77 qq78 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq81 := fun (qq38 : Cash.L.D qq45 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq42) (@Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq39) qq47 qq76 _ _ 6 1 qq63 (@Cash.L.topD ℝ qq3 qq39)
       (Cash.L.negD _ _ 5 qq66 (Cash.L.packD _ _ qq73)) (Cash.L.negD _ _ _ qq79 qq38) (@Eq.refl Bool true)
     have qq82 := @Cash.L.unpackD ℝ qq3 qq45 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq81)
     let qq84 := Cash.Proof.pre u 1 Cash.Proof.eps
     let qq85 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq84
     let qq86 := Cash.Proof.pre (Cash.L.Lg qq85) 1 Cash.Proof.eps
     let qq87 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq86
     let qq88 := Cash.Proof.pre u 1 qq41
     let qq89 := Cash.Proof.leaf ⟨30, 0, 0⟩ qq88
     let qq90 := Cash.Proof.pre (Cash.L.Lg qq89) 1 Cash.Proof.eps
     let qq91 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq90
     let qq92 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨30, 0, 0⟩ qq41)) 1 Cash.Proof.eps
     let qq93 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq92
     let qq94 := Cash.Proof.node (Cash.Proof.node qq87 qq91) qq93
     have qq95 := @Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨30, 0, 0⟩ qq41)
     have qq96 := Cash.Proof.preR u _ _ _ 1 (@Cash.Proof.epsR ℝ qq3 qq41)
     have qq97 := Cash.Proof.mLeaf _ _ _ (⟨30, 0, 0⟩) (⟨1, 0, 0⟩) (⟨30, 0, 0⟩) qq96 rfl
     have qq98 := @Cash.Proof.cLeaf ℝ qq3 qq92 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq99 := @Cash.Proof.cLeaf ℝ qq3 qq86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let qq100 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq90
     have qq101 := Cash.Proof.left0 _ _ _ _ _ qq99 (@Cash.Proof.azl ℝ qq3 qq100)
     have qq102 := Cash.Proof.both _ _ _ _ _ _ _ qq101 qq98 (@Cash.Proof.azr ℝ qq3 qq100)
     have qq103 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq95 (@Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq85) (@Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq89) qq97 (@Cash.Proof.ajs ℝ qq3 qq93 qq87) qq102
     have qq104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨30, 0, 0⟩) (⟨30, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq88) rfl
     let qq106 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq88
     have qq107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq96 rfl
     have qq109 := Cash.Proof.left0 _ _ _ _ _ qq51 (@Cash.Proof.azl ℝ qq3 qq85)
     have qq110 := @Cash.Proof.cLeaf ℝ qq3 qq84 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq111 := Cash.Proof.both _ _ _ _ _ _ _ qq54 qq110 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq112 := @Cash.Proof.cLeaf ℝ qq3 qq84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq113 := Cash.Proof.both _ _ _ _ _ _ _ qq51 qq112 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq114 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ u _ qq85 _ _ (@Cash.Proof.normAtom ℝ _ u) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) qq54) (@Cash.Proof.ajs ℝ _ qq85 _)) (And.left
       (@Tune.bounds _ _ qqi2 _ _ _ t))
     have qq115 := Cash.L.negD _ _ 6 qq111 (Cash.L.negD _ _ 5 qq113 (Cash.L.packD _ _ qq114))
     have qq117 := fun (qq108 : Cash.L.D qq85 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq85) (@Cash.L.linkOne ℝ qq3 Cash.L.Rules.realLaw) qq109
       (@Cash.Proof.azr ℝ qq3 qq87) _ 1 5 _ qq108 qq53 qq115 (@Cash.L.topD ℝ qq3 qq87) rfl
     have qq119 := fun (qq105 : Cash.L.D qq106 6) => Cash.L.Product.conflict _ _ _ qq107 _ _ _ (Cash.L.refute _ _ qq62) (Cash.L.refute _ _ qq117) qq105 rfl
     have qq120 := @Cash.L.weaken ℝ _ qq106 1 3 rfl (Cash.L.refute _ _ qq119)
     have qq121 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq3 (⟨30, 0, 0⟩) rfl) qq104 qq120
     have qq122 := @Cash.Proof.cLeaf ℝ qq3 qq92 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq123 := @Cash.Proof.cLeaf ℝ qq3 qq86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq124 := @Cash.Proof.cLeaf ℝ qq3 qq90 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let qq125 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq86
     have qq126 := @Cash.Proof.both ℝ _ qq87 qq91 qq125 qq100 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq123 qq124 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq127 := Cash.Proof.both _ _ _ _ _ _ _ qq126 qq122 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq129 := fun (qq83 : Cash.L.D qq94 3) => Cash.L.orClash _ _ _ _ qq103 qq121 (Cash.L.negD _ _ _ qq127 qq83)
     have qq130 := @Cash.L.unpackD ℝ qq3 qq94 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq129)
     have qq131 := Cash.Proof.hadd _ _ _ _ _ qq82 qq130 (@Cash.Proof.left0 ℝ _ _ qq44 qq94 _ _ (@Cash.Proof.right1 ℝ _ _ qq93 _ _ _ (@Cash.Proof.ajs ℝ _ _ qq93) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ qq44))
     have qq132 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq33 qq34 qq37) qq131 (@Cash.Proof.both ℝ _ _ _ _ qq44 _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
       (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.ajs ℝ _ _ qq44) (@Cash.Proof.aj ℝ _ _ _))
     have qq133 := @Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
     have qq134 := Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193493, 0, 0⟩) qq8 rfl
     have qq135 := @Cash.Proof.epsL ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have qq136 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) qq135 rfl
     have qq137 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 193493, 0⟩) (⟨193493, 0, 0⟩) rfl
     have qq138 := @Cash.Proof.azr ℝ qq3 (Cash.Proof.leaf ⟨83333, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq139 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ qq5 qq133 (@Cash.Proof.hpos ℝ qq3 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq3 (⟨5, 0, 0⟩) rfl) qq134 qq136 (Cash.Proof.left1 _ _ _ _ _ qq137 qq138) (@Eq.refl Bool true)
     have qq140 := @Cash.Proof.epsR ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have qq141 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 83332⟩) (⟨1, 0, 0⟩) qq140 rfl
     have qq142 := Cash.Proof.mLeaf _ _ _ (⟨0, 193493, 0⟩) (⟨1, 0, 83332⟩) (⟨0, 193493, 83332⟩) qq17 rfl
     have qq143 := Cash.Proof.mulL _ _ _ _ _ _ qq141 qq142 (@Cash.Proof.aj ℝ _ _ _)
     have qq144 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 83332⟩) rfl) qq143 (Cash.L.packD _ _ qq139)
     have qq145 := @Cash.L.unpackD ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 193493, 83332⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq144
     have qq146 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) qq140 rfl
     have qq147 := Cash.Proof.mLeaf _ _ _ (⟨0, 193493, 83332⟩) (⟨3, 0, 0⟩) (⟨0, 580479, 83332⟩) qq17 rfl
     have qq148 := Cash.Proof.mulL _ _ _ _ _ _ qq146 qq147 (@Cash.Proof.aj ℝ _ _ _)
     have qq149 := Cash.Proof.hmul _ _ _ _ _ qq145 (@Cash.Proof.hpos ℝ qq3 (⟨3, 0, 0⟩) rfl) qq148
     let qq151 := Cash.Proof.pre price 1 Cash.Proof.eps
     let qq152 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq151
     let qq153 := Cash.Proof.pre (Cash.L.Lg qq152) 1 Cash.Proof.eps
     let qq154 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq153
     let qq155 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq151
     let qq156 := Cash.Proof.pre (Cash.L.Lg qq155) 1 Cash.Proof.eps
     let qq157 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq156
     let qq158 := Cash.Proof.node qq154 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq157)
     have qq159 := @Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq155
     have qq160 := @Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq152
     have qq161 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq151) rfl
     have qq162 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq5 qq159 qq160 qq161 (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.left1 ℝ _ qq154 _ _ _ qq154 (@Cash.Proof.both ℝ _ _ qq157 _ _ _ _ _ qq26 (@Cash.Proof.cLeaf ℝ _ qq156 _ _ (@Eq.refl Bool true))
       (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ qq154))
     have qq163 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq151) rfl
     have qq166 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ qq3 Cash.Proof.z))
       (@Cash.Proof.azr ℝ _ _)) (And.left (Protocols.rate p.t))
     have qq167 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq3 2) (@Cash.Proof.normAtom ℝ qq3 price) qq161
     let qq168 := Cash.Proof.pre (Wing.q p.t) 1 Cash.Proof.eps
     have qq169 := @Cash.Proof.cLeaf ℝ qq3 qq168 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq170 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Wing.q p.t)) qq169
     have qq171 := @Cash.Proof.aj ℝ qq3 qq152 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq168)
     have qq172 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq167 qq170 qq171) q
     have qq173 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq151) rfl
     have qq174 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq3 qq168) rfl
     have qq175 := Cash.Proof.mulL _ _ _ _ _ _ qq173 qq174 (@Cash.Proof.aj ℝ _ qq155 _)
     have qq176 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 1⟩) rfl) qq175 (Cash.L.packD _ _ qq172)
     have qq177 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq168) rfl
     have qq178 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq3 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq163 qq177 qq171) qq176
     have qq179 := @Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ qq168)
     have qq180 := @Cash.Proof.cLeaf ℝ qq3 qq168 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq181 := Cash.Proof.left1 _ _ _ _ _ qq180 (@Cash.Proof.azr ℝ qq3 qq152)
     let qq182 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ qq168)) 1 Cash.Proof.eps
     have qq183 := @Cash.Proof.cLeaf ℝ qq3 qq182 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq184 := Cash.Proof.left1 _ _ _ _ _ qq183 (@Cash.Proof.azr ℝ qq3 qq154)
     let qq185 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq182
     let qq186 := Cash.Proof.node qq154 qq185
     have qq188 := fun (qq164 : Cash.L.D qq155 6) => have qq165 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq3 (⟨2, 0, 0⟩) rfl) qq163 qq164 :);
       (Cash.L.OrderBox.conflict _ _ _ _ _ _ qq160 qq179 qq181 qq184 _ 1 _ _ qq165 (Cash.L.packD _ _ qq166) qq178 (@Cash.L.topD ℝ qq3 qq186) (@Eq.refl Bool true) :)
     have qq189 := @Cash.L.weaken ℝ _ qq155 1 3 rfl (Cash.L.refute _ _ qq188)
     have qq190 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq3 (⟨2, 0, 0⟩) rfl) qq163 qq189
     have qq191 := fun (qq150 : Cash.L.D qq158 3) => Cash.L.orClash _ _ _ _ qq162 qq190 qq150
     have qq192 := @Cash.L.unpackD ℝ qq3 qq158 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq191)
     have qq193 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq153) (@Eq.refl Bool true)
     have qq194 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq17 rfl
     have qq195 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq156) (@Eq.refl Bool true)
     let qq196 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq156
     have qq197 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq196
     let qq198 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq153
     have qq199 := @Cash.Proof.aj ℝ qq3 qq198 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq196)
     have qq200 := Cash.Proof.mulL _ _ _ _ _ _ qq193 (Cash.Proof.mulL _ _ _ _ _ _ qq194 qq195 qq197) qq199
     have qq201 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq198
     have qq202 := @Cash.Proof.aLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 580479, 83332⟩) (⟨1, 0, 0⟩) (⟨0, 497146, 83332⟩) rfl
     have qq203 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 497146, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq196
     have qq204 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq198) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 497146, 83332⟩
       (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq196)
     have qq205 := Cash.Proof.both _ _ _ _ _ _ _ qq201 (Cash.Proof.right0 _ _ _ _ _ qq202 qq203) qq204
     have qq206 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq149 (Cash.Proof.heqMul _ _ _ qq192 qq200) qq205
     let qq208 := Cash.Proof.pre u 1 (Cash.Proof.pre (Wing.q p.t) 1 qq41)
     let qq209 := Cash.Proof.leaf ⟨30, 0, 0⟩ qq208
     let qq210 := Cash.Proof.pre (Cash.L.Lg qq209) 1 Cash.Proof.eps
     let qq211 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq210
     let qq212 := Cash.Proof.pre A 1 (Cash.Proof.pre price 1 qq84)
     let qq213 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq212
     let qq214 := Cash.Proof.pre (Cash.L.Lg qq213) 1 Cash.Proof.eps
     let qq215 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq214
     let qq216 := Cash.Proof.node qq211 qq215
     have qq217 := @Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq209
     have qq218 := @Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq213
     have qq220 := Cash.Proof.preL price _ _ _ 1 (@Cash.Proof.epsL ℝ qq3 qq84)
     have qq221 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL A _ _ _ 1 qq220) rfl
     let qq223 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre A 1 qq151)
     have qq224 := Cash.Proof.preL A _ _ _ 1 (@Cash.Proof.epsL ℝ qq3 qq151)
     have qq225 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq224 rfl
     have qq228 := fun (qq226 : Cash.L.D qq39 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq42) (@Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq39) qq47 qq76 _ _ 6 7 qq63 qq226
       (Cash.L.negD _ _ 5 qq66 (Cash.L.packD _ _ qq73)) (@Cash.L.negD ℝ _ qq45 _ 7 qq79 (@Cash.L.topD ℝ _ qq45)) rfl
     have qq230 := fun (qq222 : Cash.L.D qq223 6) => Cash.L.Product.conflict _ _ _ qq225 _ _ _ (Cash.L.refute _ _ qq228) (Cash.L.refute _ _ qq188) qq222 rfl
     have qq232 := fun (qq219 : Cash.L.D qq213 6) => Cash.L.Product.conflict _ _ _ qq221 _ _ _ (Cash.L.refute _ _ qq230) (Cash.L.refute _ _ qq117) qq219 rfl
     have qq233 := Cash.Proof.mLeaf _ _ _ (⟨30, 0, 0⟩) (⟨1, 0, 0⟩) (⟨30, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq41) rfl
     have qq234 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq3 30) (@Cash.Proof.normAtom ℝ qq3 p.C) qq233
     have qq235 := Cash.Proof.normMul _ _ _ _ _ qq234 (@Cash.Proof.normAtom ℝ qq3 u) qq97
     have qq236 := Cash.Proof.preL (Wing.q p.t) _ _ _ 1 (@Cash.Proof.epsL ℝ qq3 qq41)
     have qq237 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨30, 0, 0⟩) (⟨30, 0, 0⟩) (Cash.Proof.preR u _ _ _ 1 qq236) (@Eq.refl Bool true)
     have qq238 := @Cash.Proof.normMul ℝ _ (Wing.q p.t) (30 * p.C * u) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq168) qq89 qq209 (@Cash.Proof.normAtom ℝ qq3 (Wing.q p.t)) qq235 qq237
     have qq239 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 A) (@Cash.Proof.normAtom ℝ qq3 price) qq225
     have qq240 := Cash.Proof.normMul _ _ _ _ _ qq239 (@Cash.Proof.normAtom ℝ qq3 u) qq221
     have qq241 := @Cash.Proof.cLeaf ℝ qq3 qq212 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq242 := @Cash.Proof.aj ℝ qq3 qq209 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq212)
     have qq243 := Cash.Proof.normSub _ _ _ _ _ qq238 (Cash.Proof.normNeg _ _ _ qq240 qq241) qq242
     have qq245 := Cash.Proof.mLeaf _ _ _ (⟨30, 0, 0⟩) (⟨1, 0, 29⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq208) rfl
     have qq246 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 29⟩) (⟨0, 1, 29⟩) (@Cash.Proof.epsR ℝ qq3 qq212) rfl
     have qq247 := Cash.Proof.mulL _ _ _ _ _ _ qq245 qq246 (@Cash.Proof.aj ℝ _ _ _)
     have qq249 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨30, 0, 0⟩) (⟨30, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq208) rfl
     have qq250 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 29⟩) (⟨30, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq212) rfl
     have qq252 := @Cash.Proof.cLeaf ℝ qq3 qq212 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq253 := @Cash.Proof.left1 ℝ _ qq209 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq212) qq213 Cash.Proof.z qq209 qq252 (@Cash.Proof.azr ℝ qq3 qq209)
     have qq254 := @Cash.Proof.cLeaf ℝ qq3 qq214 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let qq255 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq214
     have qq256 := @Cash.Proof.left1 ℝ _ qq211 qq215 qq255 Cash.Proof.z qq211 qq254 (@Cash.Proof.azr ℝ qq3 qq211)
     have qq257 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq3 (⟨30, 0, 0⟩) rfl) qq249 (@Cash.L.topD ℝ _ _)
     let qq262 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq92
     let qq263 := Cash.Proof.pre (Cash.L.Lg qq50) 1 Cash.Proof.eps
     let qq264 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq263
     let qq265 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) qq264
     let qq266 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq262) qq265
     have qq267 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq268 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq93 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z qq93 qq267 (@Cash.Proof.azl ℝ qq3 qq93)
     have qq269 := @Cash.Proof.cLeaf ℝ qq3 qq263 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq270 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq271 := Cash.Proof.both _ _ _ _ _ _ _ qq270 qq26 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq272 := Cash.Proof.both _ _ _ _ _ _ _ qq271 qq269 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq273 := Cash.Proof.both _ _ _ _ _ _ _ qq268 qq272 (@Cash.Proof.azr ℝ qq3 qq93)
     have qq274 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨10, 0, 0⟩) (⟨30, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
     have qq275 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
     have qq276 := Cash.L.assemble _ _ _ _ _ _ qq5 qq133 (@Cash.Proof.hpos ℝ qq3 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq3 (⟨5, 0, 0⟩) rfl) qq275 (@Cash.Proof.ajs ℝ _ _ _)
     have qq277 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq278 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
     have qq279 := Cash.L.assemble _ _ _ _ _ _ qq4 qq276 (@Cash.Proof.hpos ℝ qq3 (⟨3, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq3 (⟨10, 0, 0⟩) rfl) qq274 (Cash.Proof.right1 _ _ _ _ _ qq277 qq278)
     have qq280 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) qq264
     have qq281 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq265
     have qq282 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq279 (@Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq50) qq95 qq233 (Cash.Proof.left1 _ _ _ _ _ qq280 qq281) qq273
     have qq283 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨30, 0, 0⟩) (⟨30, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq41) rfl
     have qq284 := @Cash.L.weaken ℝ _ qq50 1 3 rfl (Cash.L.refute _ _ qq62)
     have qq285 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq3 (⟨30, 0, 0⟩) rfl) qq283 qq284
     have qq286 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq287 := Cash.Proof.both _ _ _ _ _ _ _ qq286 qq98 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq288 := @Cash.Proof.cLeaf ℝ qq3 qq263 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq289 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq290 := Cash.Proof.both _ _ _ _ _ _ _ qq21 qq289 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq291 := Cash.Proof.both _ _ _ _ _ _ _ qq290 qq288 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq292 := Cash.Proof.both _ _ _ _ _ _ _ qq287 qq291 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq294 := fun (qq261 : Cash.L.D qq266 3) => Cash.L.orClash _ _ _ _ qq282 qq285 (Cash.L.negD _ _ _ qq292 qq261)
     have qq295 := @Cash.L.unpackD ℝ qq3 qq266 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq294)
     let qq297 := Cash.Proof.pre (Cash.L.Lg qq223) 1 Cash.Proof.eps
     let qq298 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq297
     let qq299 := Cash.Proof.node qq87 (Cash.Proof.node qq215 qq298)
     have qq300 := @Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq223
     have qq301 := @Cash.Proof.cLeaf ℝ qq3 qq297 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let qq302 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq297
     have qq303 := @Cash.Proof.left1 ℝ _ qq255 qq302 qq298 Cash.Proof.z qq255 qq301 (@Cash.Proof.azr ℝ qq3 qq255)
     have qq304 := Cash.Proof.both _ _ _ _ _ _ _ qq99 qq303 (@Cash.Proof.azl ℝ qq3 qq255)
     have qq305 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq300 (@Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq85) qq218 qq221 (@Cash.Proof.ajs ℝ qq3 qq298 qq87) qq304
     have qq306 := @Cash.L.weaken ℝ _ qq213 1 3 rfl (Cash.L.refute _ _ qq232)
     have qq307 := @Cash.Proof.cLeaf ℝ qq3 qq297 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq308 := @Cash.Proof.both ℝ _ qq215 qq298 qq255 qq302 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq254 qq307 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq309 := @Cash.Proof.both ℝ _ qq87 (Cash.Proof.node qq215 qq298) qq125 (Cash.Proof.node qq255 qq302) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq123 qq308 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq311 := fun (qq296 : Cash.L.D qq299 3) => Cash.L.orClash _ _ _ _ qq305 qq306 (Cash.L.negD _ _ _ qq309 qq296)
     have qq312 := @Cash.L.unpackD ℝ qq3 qq299 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq311)
     have qq313 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq86) (@Eq.refl Bool true)
     have qq314 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq214) (@Eq.refl Bool true)
     have qq315 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq297) (@Eq.refl Bool true)
     have qq316 := @Cash.Proof.mulL ℝ _ qq215 qq298 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq255 qq302 (Cash.Proof.node qq255 qq302) qq314 qq315 (@Cash.Proof.aj ℝ qq3 qq255 qq302)
     have qq317 := @Cash.Proof.aj ℝ qq3 qq125 (Cash.Proof.node qq255 qq302)
     have qq318 := Cash.Proof.heqMul _ _ _ qq312 (Cash.Proof.mulL _ _ _ _ _ _ qq313 qq316 qq317)
     let qq319 := Cash.Proof.node qq262 qq302
     have qq320 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq3 qq262 qq302) (@Cash.Proof.aj ℝ qq3 qq255 qq319)
     let qq321 := Cash.Proof.node qq255 qq319
     have qq322 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq321
     let qq323 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq321
     have qq324 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq320 qq322) (@Cash.Proof.aj ℝ qq3 qq125 qq323)
     have qq325 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node qq125 qq323) qq265
     have qq326 := Cash.Proof.hadd _ _ _ _ _ qq295 qq318 (Cash.Proof.left0 _ _ _ _ _ qq324 qq325)
     let qq328 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq40
     let qq329 := Cash.Proof.node (Cash.Proof.node qq298 qq328) qq157
     have qq330 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq39) qq159 qq300 qq225 (@Cash.Proof.aj ℝ _ _ qq196) (@Cash.Proof.both ℝ _ _ qq157 _ qq196 qq298 _ qq298
       (@Cash.Proof.left1 ℝ _ qq298 qq328 _ _ qq298 qq74 (@Cash.Proof.azr ℝ _ qq298)) (@Cash.Proof.cLeaf ℝ _ qq156 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ qq298))
     have qq331 := @Cash.L.weaken ℝ _ qq223 1 3 rfl (Cash.L.refute _ _ qq230)
     have qq332 := fun (qq327 : Cash.L.D qq329 3) => Cash.L.orClash _ _ _ _ qq330 qq331 qq327
     have qq333 := @Cash.L.unpackD ℝ qq3 qq329 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq332)
     have qq334 := @Cash.Proof.left1 ℝ _ qq262 qq302 qq298 Cash.Proof.z qq262 qq301 (@Cash.Proof.azr ℝ qq3 qq262)
     let qq335 := Cash.Proof.node qq262 qq328
     have qq336 := @Cash.Proof.right0 ℝ _ qq298 qq328 qq319 qq262 qq335 qq334 (@Cash.Proof.aj ℝ qq3 qq262 qq328)
     have qq337 := Cash.Proof.left1 _ _ _ _ _ qq336 (@Cash.Proof.aj ℝ qq3 qq255 qq335)
     let qq338 := Cash.Proof.node qq255 qq335
     have qq339 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq338
     let qq340 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq338
     have qq341 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq337 qq339) (@Cash.Proof.aj ℝ qq3 qq125 qq340)
     let qq342 := Cash.Proof.node qq264 qq157
     have qq343 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) qq342
     have qq344 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq3 qq264 qq157) qq343
     let qq345 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) qq342
     have qq346 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node qq125 qq340) qq345
     have qq347 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq326 qq333 (Cash.Proof.both _ _ _ _ _ _ _ qq341 qq344 qq346)
     have qq348 := @Cash.Proof.right0 ℝ _ qq255 qq335 qq215 Cash.Proof.z qq335 qq254 (@Cash.Proof.azl ℝ qq3 qq335)
     have qq349 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq335
     let qq350 := Cash.Proof.node qq125 qq211
     let qq351 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq335
     have qq352 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq3 qq211 qq125) (Cash.Proof.right1 _ _ _ _ _ qq348 qq349) (@Cash.Proof.aj ℝ qq3 qq350 qq351)
     have qq353 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node qq350 qq351) qq345
     have qq355 := @Cash.Proof.aLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) rfl
     have qq356 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq198
     let qq357 := Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq198
     have qq358 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq355 qq356) (@Cash.Proof.aj ℝ qq3 qq357 qq335)
     let qq359 := Cash.Proof.node qq357 qq335
     have qq360 := Cash.Proof.right1 _ _ _ _ _ qq358 (@Cash.Proof.aj ℝ qq3 qq350 qq359)
     have qq361 := @Cash.Proof.cLeaf ℝ qq3 qq156 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq362 := @Cash.Proof.right1 ℝ _ qq264 qq157 qq196 Cash.Proof.z qq264 qq361 (@Cash.Proof.azr ℝ qq3 qq264)
     have qq363 := @Cash.Proof.aLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 497146, 83332⟩) (⟨1, 0, 0⟩) (⟨0, 413813, 83332⟩) rfl
     have qq364 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 413813, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq365 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 413813, 83332⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) qq264
     have qq366 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq363 qq364) qq362 qq365
     have qq367 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node qq350 qq359) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
       ⟨0, 413813, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) qq264)
     have qq369 := Cash.Proof.both _ _ _ _ _ _ _ qq123 (@Cash.Proof.ajs ℝ qq3 qq91 qq211) (@Cash.Proof.azl ℝ _ _)
     let qq370 := Cash.Proof.node qq211 qq91
     have qq371 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨184693606452292529084501547, 0, 520831249999999999⟩ Cash.Proof.eps) qq370
     have qq372 := Cash.Proof.both _ _ _ _ _ _ _ qq122 qq77 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq373 := Cash.Proof.right1 _ _ _ _ _ qq372 (@Cash.Proof.azr ℝ qq3 qq357)
     let qq374 := Cash.Proof.node (Cash.Proof.leaf ⟨184693606452292529084501547, 0, 520831249999999999⟩ Cash.Proof.eps) qq370
     have qq375 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq369 qq371) qq373 (@Cash.Proof.aj ℝ qq3 qq374 qq357)
     have qq376 := @Cash.Proof.aLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2664565464837165813, 5208312499⟩) (⟨0, 413813, 83332⟩) (⟨0, 2664565490700478313, 5208312499⟩) rfl
     have qq377 := @Cash.Proof.ajs ℝ qq3 qq44 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let qq378 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq44
     have qq379 := @Cash.Proof.aj ℝ qq3 qq378 (Cash.Proof.leaf ⟨0, 2664565490700478313, 5208312499⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let qq380 := Cash.Proof.node qq378 (Cash.Proof.leaf ⟨0, 2664565490700478313, 5208312499⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq381 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ qq377 qq376 qq379) (@Cash.Proof.aj ℝ qq3 qq380 qq264)
     have qq382 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node qq374 qq357) (Cash.Proof.node qq380 qq264)
     have qq385 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq3 (⟨2, 0, 0⟩) rfl) qq163 (@Cash.L.topD ℝ qq3 qq155)
     have qq387 := fun (qq384 : Cash.L.D qq186 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq160 qq179 qq181 qq184 _ 1 _ _ qq385 (Cash.L.packD _ _ qq166) qq178 qq384 rfl
     have qq388 := @Cash.L.unpackD ℝ qq3 qq186 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq387)
     let qq390 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 3⟩ qq43) (Cash.Proof.leaf
       ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 3⟩ qq263))
     have qq391 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨625, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
     have qq392 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
     have qq393 := @Cash.Proof.aLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
     have qq394 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
     have qq395 := @Cash.Proof.aLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have qq396 := Cash.L.assemble _ _ _ _ _ _ qq5 qq5 (@Cash.Proof.hpos ℝ qq3 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq3 (⟨2, 0, 0⟩) rfl) qq394 qq395
     have qq397 := Cash.L.assemble _ _ _ _ _ _ qq396 qq396 (@Cash.Proof.hpos ℝ qq3 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq3 (⟨4, 0, 0⟩) rfl) qq392 qq393
     have qq398 := Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨25, 0, 0⟩) (⟨625, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
     have qq399 := @Cash.Proof.aLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
     have qq400 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨25, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
     have qq401 := @Cash.Proof.aLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have qq402 := Cash.L.assemble _ _ _ _ _ _ qq133 qq133 (@Cash.Proof.hpos ℝ qq3 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq3 (⟨5, 0, 0⟩) rfl) qq400 qq401
     have qq403 := Cash.L.assemble _ _ _ _ _ _ qq402 qq402 (@Cash.Proof.hpos ℝ qq3 (⟨25, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq3 (⟨25, 0, 0⟩) rfl) qq398 qq399
     have qq404 := @Cash.Proof.ajs ℝ qq3 (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq405 := Cash.L.assemble _ _ _ _ _ _ qq397 qq403 (@Cash.Proof.hpos ℝ qq3 (⟨16, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq3 (⟨625, 0, 0⟩) rfl) qq391 qq404
     have qq406 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
     have qq407 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
     have qq408 := @Cash.Proof.left1 ℝ _ qq75 (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z qq75 qq407 (@Cash.Proof.azr ℝ qq3 qq75)
     have qq409 := Cash.Proof.both _ _ _ _ _ _ _ qq408 qq269 (@Cash.Proof.azr ℝ qq3 qq75)
     have qq410 := Cash.Proof.both _ _ _ _ _ _ _ qq406 qq409 (@Cash.Proof.azl ℝ qq3 qq75)
     have qq411 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq405 (@Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq50) (@Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq42) qq67 (@Cash.Proof.left1 ℝ _ _ _ qq264 _ _ (@Cash.Proof.aj ℝ _ _ qq264)
       (@Cash.Proof.aj ℝ _ _ _)) qq410
     have qq412 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq3 (⟨10000, 0, 0⟩) rfl) qq48 qq284
     have qq413 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) qq140 rfl
     have qq414 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq263) rfl
     have qq415 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq43) rfl
     have qq416 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) qq17 rfl
     have qq417 := Cash.Proof.mulL _ _ _ _ _ _ qq415 qq416 (@Cash.Proof.aj ℝ _ qq75 _)
     let qq418 := Cash.Proof.node qq75 (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let qq419 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq263
     have qq420 := Cash.Proof.mulL _ _ _ _ _ _ qq417 qq414 (@Cash.Proof.aj ℝ qq3 qq418 qq419)
     have qq421 := Cash.Proof.mulL _ _ _ _ _ _ qq413 qq420 (@Cash.Proof.aj ℝ _ _ _)
     have qq422 := @Cash.Proof.cLeaf ℝ qq3 qq263 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
     have qq423 := @Cash.Proof.cLeaf ℝ qq3 qq43 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
     have qq424 := Cash.Proof.both _ _ _ _ _ _ _ qq423 qq289 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq425 := Cash.Proof.both _ _ _ _ _ _ _ qq424 qq422 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq426 := Cash.Proof.both _ _ _ _ _ _ _ qq286 qq425 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq428 := fun (qq389 : Cash.L.D qq390 3) => have qq427 := (Cash.L.posScaleD _ _ _ 3 (@Cash.Proof.hpos ℝ qq3 (⟨4, 0, 0⟩) rfl) qq421 (Cash.L.negD _ _ _ qq426 qq389) :); (Cash.L.orClash _ _ _ _ qq411 qq412 qq427 :)
     have qq429 := @Cash.L.unpackD ℝ qq3 qq390 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq428)
     have qq430 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) qq140 rfl
     have qq431 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨0, 4, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq263) rfl
     have qq432 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq43) rfl
     have qq433 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) qq17 rfl
     have qq434 := Cash.Proof.mulL _ _ _ _ _ _ qq432 qq433 (@Cash.Proof.aj ℝ _ qq75 _)
     have qq435 := Cash.Proof.mulL _ _ _ _ _ _ qq434 qq431 (@Cash.Proof.aj ℝ qq3 qq418 qq419)
     have qq436 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node qq418 qq419)
     have qq437 := Cash.Proof.heqMul _ _ _ qq429 (Cash.Proof.mulL _ _ _ _ _ _ qq430 qq435 qq436)
     have qq438 := Cash.Proof.hadd _ _ _ _ _ qq388 qq437 (@Cash.Proof.both ℝ _ qq154 qq185 _ _ _ _ _ (@Cash.Proof.ajs ℝ _ qq154 _) (@Cash.Proof.right1 ℝ _ qq418 qq419 qq185 _ _ (@Cash.Proof.aj ℝ _ qq185 qq419) (@Cash.Proof.aj ℝ _ qq418 _))
       (@Cash.Proof.aj ℝ _ _ _))
     have qq439 := @Cash.Proof.hpos ℝ qq3 (⟨50000000, 0, 34657358⟩) rfl
     have qq440 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
     have qq441 := @Cash.Proof.azl ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq442 := Cash.L.log2Lower _ _ qq5 (Cash.Proof.left0 _ _ _ _ _ qq440 qq441)
     have qq443 := Cash.Proof.both _ _ _ _ _ _ _ qq440 qq289 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq444 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
     have qq445 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) qq17 rfl
     have qq446 := Cash.Proof.mulL _ _ _ _ _ _ qq444 qq445 (@Cash.Proof.aj ℝ _ _ _)
     have qq447 := Cash.L.posScaleD _ _ _ 2 qq439 qq446 (Cash.L.negD _ _ 1 qq443 (Cash.L.packD _ _ qq442))
     have qq448 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
     have qq449 := Cash.Proof.both _ _ _ _ _ _ _ qq54 qq448 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq450 := @Cash.L.unpackD ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ qq449 qq447)
     have qq451 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨184693606452292529084501547, 0, 520831249999999999⟩) (⟨0, 184693606452292529084501547, 520831249999999999⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
     have qq452 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨184693606452292529084501547, 0, 520831249999999999⟩) (⟨5329131006557439333, 0, 10416624999⟩) qq17 rfl
     have qq453 := Cash.Proof.mulL _ _ _ _ _ _ qq451 qq452 (@Cash.Proof.aj ℝ _ _ _)
     let qq454 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq154
     have qq455 := @Cash.Proof.ajs ℝ qq3 qq454 (Cash.Proof.leaf ⟨0, 184693606452292529084501547, 520831249999999999⟩ Cash.Proof.eps)
     have qq456 := @Cash.Proof.aLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 4, 0⟩) (⟨5329131006557439333, 0, 10416624999⟩) (⟨5329130964890939333, 0, 10416624999⟩) rfl
     have qq457 := @Cash.Proof.aj ℝ qq3 qq75 (Cash.Proof.leaf ⟨5329130964890939333, 0, 10416624999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let qq458 := Cash.Proof.node qq75 (Cash.Proof.leaf ⟨5329130964890939333, 0, 10416624999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let qq459 := Cash.Proof.node qq185 qq419
     have qq460 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq456 qq457) (@Cash.Proof.aj ℝ qq3 qq458 qq459)
     have qq461 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 184693606452292529084501547, 520831249999999999⟩ Cash.Proof.eps) qq454) (Cash.Proof.node qq458 qq459)
     have qq462 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq438 (Cash.Proof.hmul _ _ _ _ _ qq450 qq34 qq453) (Cash.Proof.both _ _ _ _ _ _ _ qq455 qq460 qq461)
     let qq464 := Cash.Proof.node qq370 qq185
     let qq466 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq208
     have qq467 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR u _ _ _ 1 qq236) rfl
     have qq469 := fun (qq465 : Cash.L.D qq466 6) => Cash.L.Product.conflict _ _ _ qq467 1 _ _ (Cash.L.packD _ _ qq166) (Cash.L.refute _ _ qq119) qq465 rfl
     have qq470 := @Cash.L.weaken ℝ _ qq466 1 3 rfl (Cash.L.refute _ _ qq469)
     have qq471 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq3 (⟨30, 0, 0⟩) rfl) qq249 qq470
     have qq473 := fun (qq463 : Cash.L.D qq464 3) => Cash.L.orClash _ _ _ _ (@Cash.L.prodLinked ℝ _ _ _ qq89 qq209 _ qq100 qq211 _ qq464 qq179 (@Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw qq89) qq217 qq237 (@Cash.Proof.ajs ℝ _ _ qq100)
       (@Cash.Proof.both ℝ _ qq370 qq185 qq100 _ qq211 _ qq211 (@Cash.Proof.left1 ℝ _ qq211 qq91 qq100 _ qq211 qq124 (@Cash.Proof.azr ℝ qq3 qq211)) qq183 (@Cash.Proof.azr ℝ qq3 qq211))) qq471 qq463
     have qq474 := @Cash.L.unpackD ℝ qq3 qq464 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq473)
     have qq475 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq182) (@Eq.refl Bool true)
     have qq476 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq210) (@Eq.refl Bool true)
     have qq477 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq90) (@Eq.refl Bool true)
     let qq478 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq210
     have qq479 := Cash.Proof.mulL _ _ _ _ _ _ qq476 qq477 (@Cash.Proof.aj ℝ qq3 qq478 qq100)
     let qq480 := Cash.Proof.node qq478 qq100
     have qq481 := @Cash.Proof.aj ℝ qq3 qq480 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq182)
     have qq482 := Cash.Proof.heqMul _ _ _ qq474 (Cash.Proof.mulL _ _ _ _ _ _ qq479 qq475 qq481)
     have qq483 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 184693606452292529084501547, 520831249999999999⟩ Cash.Proof.eps) qq480
     let qq484 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 184693606452292529084501547, 520831249999999999⟩ Cash.Proof.eps) qq480
     have qq485 := Cash.Proof.left0 _ _ _ _ _ qq483 (@Cash.Proof.aj ℝ qq3 qq484 qq454)
     have qq486 := @Cash.Proof.left0 ℝ _ qq185 qq419 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq182) Cash.Proof.z qq419 qq183 (@Cash.Proof.azl ℝ qq3 qq419)
     have qq487 := Cash.Proof.left1 _ _ _ _ _ qq486 (@Cash.Proof.aj ℝ qq3 qq458 qq419)
     have qq488 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node qq484 qq454) (Cash.Proof.node qq458 qq419)
     have qq489 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq462 qq482 (Cash.Proof.both _ _ _ _ _ _ _ qq485 qq487 qq488)
     have qq490 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨184693606452292529084501547, 0, 520831249999999999⟩) (⟨0, 184693606452292529084501547, 520831249999999999⟩) rfl
     have qq491 := @Cash.Proof.cLeaf ℝ qq3 qq210 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq492 := @Cash.Proof.both ℝ _ qq211 qq91 qq478 qq100 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq491 qq124 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq493 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨184693606452292529084501547, 0, 520831249999999999⟩ Cash.Proof.eps) qq370 (Cash.Proof.leaf
       ⟨0, 184693606452292529084501547, 520831249999999999⟩ Cash.Proof.eps) qq480 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq490 qq492 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq494 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have qq495 := @Cash.Proof.cLeaf ℝ qq3 qq153 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq496 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq198 (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq154 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq494 qq495 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq497 := Cash.Proof.both _ _ _ _ _ _ _ qq493 qq496 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
     have qq498 := @Cash.Proof.aLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2664565490700478313, 5208312499⟩) (⟨5329130964890939333, 0, 10416624999⟩) (⟨0, 198121, 124999⟩) rfl
     have qq499 := @Cash.Proof.azr ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq500 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 198121, 124999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq501 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq78 qq499) qq498 qq500
     have qq502 := @Cash.Proof.azr ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 198121, 124999⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
     have qq503 := Cash.Proof.both _ _ _ _ _ _ _ qq497 (Cash.Proof.both _ _ _ _ _ _ _ qq501 qq288 qq502) (@Cash.Proof.azl ℝ _ _)
     have qq506 := fun (qq1 : ¬Wing.q p.t * (30 * p.C * u) ≤ A * price * u) => have qq244 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq243 (@Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq248 := (Cash.L.posScaleD _ _ _ 1
       (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 29⟩) rfl) qq247 (Cash.L.packD _ _ qq244) :); have qq251 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq3 (⟨30, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq249 qq250 qq242) qq248 :);
       have qq259 := (fun (qq207 : Cash.L.D qq216 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq217 qq218 qq253 qq256 _ _ _ _ qq257 (Cash.L.refute _ _ qq232) qq251 qq207 (@Eq.refl Bool true) :);
       have qq260 := (@Cash.L.unpackD ℝ qq3 qq216 Cash.Proof.Kind.gt (Cash.L.refute _ _ qq259) :); have qq354 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq260 qq347 (Cash.Proof.right0 _ _ _ _ _ qq352 qq353) :);
       have qq368 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq206 qq354 (Cash.Proof.both _ _ _ _ _ _ _ qq360 qq366 qq367) :); have qq383 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq132 qq368
       (Cash.Proof.both _ _ _ _ _ _ _ qq375 qq381 qq382) :); have qq504 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq383 qq489 qq503 :); have qq505 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq24 qq504
       (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ qq270 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) :); (Cash.Proof.hfalse qq505 :)
     exact Classical.byContradiction qq506)

end Plan

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
