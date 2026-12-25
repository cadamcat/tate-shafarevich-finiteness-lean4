-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Sealed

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

namespace Cashbox

variable {k : ℕ}

section
omit [NumberField K]

/-- Radix register: start at 0, update k times. -/
def roll (n : ℕ) (f : Fin k → 𝓞 K) : ℕ → 𝓞 K
  | 0 => 0
  | i+1 => roll n f i * n + if h : i < k then f ⟨i,h⟩ else 0

theorem step (n) (f : Fin k → 𝓞 K) {i : ℕ} (h : i < k) :
    roll n f (i+1) = roll n f i * n + f ⟨i,h⟩ := by rw [roll,dif_pos h]

theorem har_step (n) (f : Fin k → 𝓞 K) {i} (h : i < k) (σ : Arch K) :
    har σ (roll n f (i+1)) = n * har σ (roll n f i) + har σ (f ⟨i,h⟩) := by
  rw [step _ _ h,map_add,←nsmul_eq_mul',map_nsmul,nsmul_eq_mul]

end


/-- Projective target for the register at step i. -/
def mirror (n k i : ℕ) (a : 𝓞 K) (σ : Arch K) : ℝ :=
  (har σ a / (n:ℝ)^k) * (n:ℝ)^i

/-- New signals: deviation from rounded targets. -/
def digit (n : ℕ) (f : Fin k → 𝓞 K) (i : Fin k) :=
  roll n f i - HR.approx (mirror n k i (roll n f k))

theorem decode {n} {f g : Fin k → 𝓞 K}
    (e : roll n f k = roll n g k) (d : ∀ i, digit n f i = digit n g i) :
    f = g := by
  have r (j) (h : j ≤ k) : roll n f j = roll n g j := by
    rcases h.eq_or_lt with rfl | l
    · exact e
    simpa [digit,e] using d ⟨j,l⟩
  funext i
  have h := r (i.val+1) i.isLt
  rw [step _ _ i.isLt,step _ _ i.isLt,r i i.isLt.le] at h
  exact add_left_cancel h

section Bounds
variable {n : ℕ} (p : 2 ≤ n) {f : Fin k → 𝓞 K} {w : ℝ}
         (h : ∀ i, Encoder.Cube w (f i))
include p h

omit [NumberField K] in
theorem close {i} (le : i ≤ k) (σ : Arch K) :
    |har σ (roll n f i) - mirror n k i (roll n f k) σ| ≤ exp w / (n-1) / 2 := by
  induction le using Nat.decreasingInduction with
  | self =>
    have nz : (n:ℝ)^k ≠ 0 := by (set_option backward.isDefEq.respectTransparency false in
                                 exact (by positivity : (HPow.hPow (α := ℝ) (Nat.cast n) k ≠ OfNat.ofNat (nat_lit 0))))
    rw [mirror,div_mul_cancel₀ _ nz]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := DFunLike.coe (har σ) (roll n f k) - DFunLike.coe (har σ) (roll n f k)
     let q3 := |q2|
     let q4 : ℝ := Nat.cast n - 1
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q8 := q4⁻¹
     have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q10 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp w) 1 Cash.Proof.eps))
     have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (rexp w)) q9 q10
     have q12 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 (And.left (Cash.L.Rules.exp w))
     have q14 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 q4))
     have q20 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q21 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q22 := Cash.Proof.both _ _ _ _ _ _ _ q20 q21 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) q22
     have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q23 (@Cash.Proof.azl ℝ _ _)
     have q27 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q6) q27
     have q29 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast n)) q28 q29
     have q31 := Cash.L.linkGiven _ _ _ q30 (@Cash.Proof.normAtom ℝ q6 (log q4))
     have q32 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl)
     have q33 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q34 := Cash.Proof.both _ _ _ _ _ _ _ q27 q33 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q35 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q36 := Cash.Proof.both _ _ _ _ _ _ _ q35 q21 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q37 := @Cash.Proof.sendCmp ℝ q6 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 2 n p
     have q38 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 2) q38
     have q40 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
     have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast n)) q39 q40
     have q42 := Cash.L.packD _ _ (Cash.Proof.certify _ _ _ _ q41 q37)
     have q43 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
     have q44 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)
     have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q44 rfl
     have q46 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
     have q47 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q43 q45 q46) (Cash.L.negD _ _ 5 q36 q42)
     have q48 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
     have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
     have q50 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
     have q51 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q48 q49 q50) (Cash.L.negD _ _ _ q34 q47)
     have q53 := fun (q26 : Cash.L.D (K := ℝ) (Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } Cash.Proof.eps) (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } (Cash.Proof.pre
       (Nat.cast n) (nat_lit 1) Cash.Proof.eps))) (nat_lit 5)) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q31 (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)
       (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.azr ℝ _ _) 6 1 _ _ (@Cash.L.negD ℝ _ _ _ 5 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q27 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q26) q32 q51 (@Cash.L.topD ℝ _ _) rfl
     have q55 := fun (q19 : q4 ≤ 0) => have q25 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 q19 :); have q54 := (Cash.L.intersect _ 5 _ (Cash.L.packD _ _ q25) (Cash.L.refute _ _ q53) :); (Cash.L.botD _ q54 :)
     have q56 := fun (q13 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8 1 Cash.Proof.eps)) 6) => have q18 := (fun (q15 : 0 < q8) => have q16 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q8 _ _ _ _
       (@Cash.Proof.normAtom ℝ _ q8) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q15 :); have q17 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q16) q13 :);
       (Cash.L.botD _ q17 :) :); (Or.elim (And.left q14) q18 q55 :)
     have q58 := fun (q7 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp w) 1 (Cash.Proof.pre q8 1 Cash.Proof.eps))) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preL ℝ _ _ _ _ _ 1
       (@Cash.Proof.epsL ℝ _ _)) rfl) 1 _ _ (Cash.L.packD _ _ q12) (Cash.L.refute _ _ q56) q7 rfl
     have q59 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (rexp w) 1 (Cash.Proof.pre q8 1 Cash.Proof.eps))
     have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q59 (@Eq.refl Bool true)
     have q61 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q60 (Cash.L.refute _ _ q58)
     have q63 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 q2))
     let q65 := |q2|
     have q66 := @Cash.Proof.normAtom ℝ q6 (DFunLike.coe (har σ) (roll n f k))
     have q67 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (DFunLike.coe (har σ) (roll n f k)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q68 := Cash.Proof.normSub _ _ _ _ _ q66 (Cash.Proof.normNeg _ _ _ q66 q67) q67
     have q69 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q70 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q69
     have q71 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
     have q79 := fun (q62 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)) 3) => have q74 := (fun (q64 : q65 = q2) => have q72 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _
       (Cash.Proof.normSub _ _ _ _ _ q68 q70 q71) q64 :); have q73 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q72) (@Cash.L.negD ℝ _ _ _ 3 q69 q62) :); (Cash.L.botD _ q73 :) :); have q78 := (fun (q75 : q65 = -q2) =>
       have q76 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ q3 _ _ _ (@Cash.Proof.normNeg ℝ _ q2 _ _ q68 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q70 q71) q75 :); have q77 := (Cash.L.intersect _ 4 3
       (Cash.L.packD _ _ q76) (@Cash.L.negD ℝ _ _ _ 3 q69 q62) :); (Cash.L.botD _ q77 :) :); (Or.elim (And.right q63) q74 q78 :)
     have q80 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre q8 1 Cash.Proof.eps)
     have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (rexp w) _ _ _ 1 q80) (@Eq.refl Bool true)
     have q82 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (rexp w)) (@Cash.Proof.normAtom ℝ q6 q8) q81
     have q83 := Eq.trans (@Cash.Rules.div_rule ℝ q6 (rexp w) q4) q82
     have q84 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q6 2) q43
     have q85 := Eq.trans (@Cash.Rules.div_rule ℝ q6 (rexp w / q4) 2) (Cash.Proof.normMul _ _ _ _ _ q83 q84 q60)
     have q86 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (rexp w) 1 (Cash.Proof.pre q8 1 Cash.Proof.eps)) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q87 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (Cash.Proof.normNeg _ _ _ q85 q86) (@Cash.Proof.ajs ℝ _ _ _)
     have q89 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (rexp w) 1 (Cash.Proof.pre q8 1 Cash.Proof.eps)) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q90 := Cash.Proof.both _ _ _ _ _ _ _ q89 q69 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q59 rfl
     have q92 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre q3 1 Cash.Proof.eps)
     have q93 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q92 (@Eq.refl Bool true)
     have q94 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp w) 1 (Cash.Proof.pre q8 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
     have q96 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) q92 rfl
     have q97 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (rexp w) 1 (Cash.Proof.pre q8 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
     have q99 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (rexp w) 1 (Cash.Proof.pre q8 1 Cash.Proof.eps)))
     have q100 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normAtom ℝ _ _)
     have q101 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q102 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (rexp w) 1 (Cash.Proof.pre q8 1 Cash.Proof.eps)))
     have q103 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log q3) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q104 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (rexp w) 1 (Cash.Proof.pre q8 1 Cash.Proof.eps)))) 1 Cash.Proof.eps))
     have q105 := @Cash.L.topD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (rexp w) 1 (Cash.Proof.pre q8 1 Cash.Proof.eps)))) 1 Cash.Proof.eps)) (Cash.Proof.leaf
       ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps)))
     have q107 := fun (q1 : ¬q3 ≤ rexp w / q4 / 2) => have q88 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q87 (@Cash.Proof.negLE ℝ _ q3 _ q1) :); have q95 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl)
       (Cash.Proof.mulL _ _ _ _ _ _ q91 q93 q94) (Cash.L.negD _ _ 1 q90 (Cash.L.packD _ _ q88)) :); have q98 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q60 q96 q97) q95 :);
       (Cash.L.OrderBox.conflict _ _ _ _ _ _ q99 q100 (Cash.Proof.left1 _ _ _ _ _ q101 q102) (Cash.Proof.left1 _ _ _ _ _ q103 q104) _ _ _ _ q61 (Cash.L.refute _ _ q79) q98 q105 (@Eq.refl Bool true) :)
     exact Classical.byContradiction q107)
  | @of_succ i lt ih =>
    have s : mirror n k (i+1) (roll n f k) σ = n * mirror n k i (roll n f k) σ := by
      unfold mirror; rw [pow_succ]; ring
    rw [har_step _ _ lt,s] at ih
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     let q2 := DFunLike.coe (har σ) (roll n f i)
     let q3 := mirror n k i (roll n f k) σ
     let q4 := q2 - q3
     let q5 := |q4|
     let q6 : ℝ := Nat.cast n - 1
     have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q9 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q10 := Cash.Proof.pre q3 1 Cash.Proof.eps
     let q11 := Cash.Proof.pre (Nat.cast n) 1 q10
     let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
     let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
     let q14 := Cash.Proof.node q12 q13
     let q15 := Cash.Proof.pre q2 1 Cash.Proof.eps
     let q16 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
     let q17 := Cash.Proof.pre q5 1 Cash.Proof.eps
     let q18 := Cash.Proof.pre (Nat.cast n) 1 q17
     let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ q18
     let q20 := Cash.Proof.node q16 q19
     let q21 := Cash.Proof.leaf ⟨0, 1, 0⟩ q17
     let q22 := Cash.Proof.pre (Nat.cast n) 1 q15
     let q23 := Cash.Proof.leaf ⟨0, 1, 0⟩ q22
     let q24 := Cash.Proof.node q21 q23
     let q25 := Cash.Proof.node q20 q24
     let q26 := Cash.Proof.node q14 q25
     have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q10) rfl
     have q28 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q10)
     have q29 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q28 rfl
     have q30 := Cash.Proof.mulL _ _ _ _ _ _ q27 q29 (@Cash.Proof.ajs ℝ _ _ _)
     have q31 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q15)
     have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q31 rfl
     have q33 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q17)
     have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q33 rfl
     have q35 := Cash.Proof.mulR _ _ _ _ _ _ q32 q34 (@Cash.Proof.ajs ℝ _ _ _)
     have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q9 q15) rfl
     have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q17) rfl
     have q38 := Cash.Proof.mulR _ _ _ _ _ _ q36 q37 (@Cash.Proof.aj ℝ _ _ _)
     let q39 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
     let q40 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
     let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
     let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
     let q43 := Cash.Proof.node q39 q40
     let q44 := Cash.Proof.node q41 q42
     have q45 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q39 q40) (@Cash.Proof.aj ℝ q9 q41 q42) (@Cash.Proof.aj ℝ q9 q43 q44)
     have q46 := Cash.Proof.mulR _ _ _ _ _ _ q30 (Cash.Proof.mulL _ _ _ _ _ _ q38 q35 q45) (@Cash.Proof.aj ℝ _ _ _)
     let q48 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
     let q49 := Cash.Proof.node q48 (Cash.Proof.node q39 q41)
     have q50 := And.right (And.right (@Cash.Rules.abs_rule ℝ q9 q4))
     let q52 := |q4|
     have q53 := @Cash.Proof.cLeaf ℝ q9 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q54 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q5) q53
     have q55 := @Cash.Proof.cLeaf ℝ q9 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q56 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q3) q55
     have q57 := @Cash.Proof.normSub ℝ _ q2 q3 q16 q13 (Cash.Proof.node q13 q16) (@Cash.Proof.normAtom ℝ q9 q2) q56 (@Cash.Proof.ajs ℝ q9 q16 q13)
     have q58 := @Cash.Proof.aj ℝ q9 q13 (Cash.Proof.node q16 q21)
     have q59 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q16 q21) q58
     have q61 := @Cash.Proof.cLeaf ℝ q9 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q62 := Cash.Proof.both _ _ _ _ _ _ _ q61 q53 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q63 := @Cash.Proof.both ℝ _ q48 (Cash.Proof.node q39 q41) q13 (Cash.Proof.node q16 q21) Cash.Proof.z Cash.Proof.z Cash.Proof.z q55 q62 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNeg ℝ _ q4 _ _ q57 (@Cash.Proof.both ℝ _ q13 q16 q48 q39 _ _ _ (@Cash.Proof.cLeaf ℝ _ q10 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q15 _ _ rfl) (@Cash.Proof.azl ℝ q9 Cash.Proof.z))) q54
       (@Cash.Proof.left1 ℝ _ q48 q39 q21 _ _ (@Cash.Proof.aj ℝ _ q39 q21) (@Cash.Proof.aj ℝ _ q48 _))
     let q70 := Cash.Proof.node q48 (Cash.Proof.node q39 q21)
     have q71 := Cash.Proof.mulR _ _ _ _ _ _ q30 (@Cash.Proof.mulL ℝ _ _ _ _ _ _ _ (@Cash.Proof.mulR ℝ _ q39 q21 _ q39 q21 _ q36 (@Cash.Proof.mLeaf ℝ _ _ q17 q17 _ _ _ (@Cash.Proof.epsL ℝ q9 q17) rfl) (@Cash.Proof.aj ℝ _ q39 q21))
       (@Cash.Proof.mulR ℝ _ q39 q21 _ q42 q19 _ q32 (@Cash.Proof.mLeaf ℝ _ _ q17 q18 _ _ _ q33 rfl) (@Cash.Proof.ajs ℝ _ q42 q19)) (@Cash.Proof.both ℝ _ q39 q21 q19 q42 _ _ _ (@Cash.Proof.aj ℝ _ q39 q19) (@Cash.Proof.aj ℝ _ q21 q42)
       (@Cash.Proof.aj ℝ _ _ _))) (@Cash.Proof.aj ℝ _ _ _)
     let q73 : ℝ := Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps
     let q74 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q73)
     have q75 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q76 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q9) q75
     let q77 := Cash.Proof.leaf ⟨1, 0, 0⟩ q73
     have q78 := @Cash.Proof.ajs ℝ q9 q77 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q79 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (Nat.cast n)) q76 q78
     have q80 := Cash.L.linkGiven _ _ _ q79 (@Cash.Proof.normAtom ℝ q9 (log q6))
     have q81 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 0⟩) rfl)
     have q82 := @Cash.Proof.cLeaf ℝ q9 q73 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q83 := Cash.Proof.both _ _ _ _ _ _ _ q75 q82 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q84 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q85 := @Cash.Proof.cLeaf ℝ q9 q73 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q86 := Cash.Proof.both _ _ _ _ _ _ _ q84 q85 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q87 := @Cash.Proof.sendCmp ℝ q9 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 2 n p
     have q88 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q89 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q9 2) q88
     have q90 := @Cash.Proof.ajs ℝ q9 q77 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
     have q91 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (Nat.cast n)) q89 q90
     have q92 := Cash.L.packD _ _ (Cash.Proof.certify _ _ _ _ q91 q87)
     have q93 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q94 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q73) rfl
     have q95 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q73)
     have q96 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q93 q94 q95) (Cash.L.negD _ _ 5 q86 q92)
     have q97 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q73) rfl
     have q99 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q77
     have q100 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q97 q98 q99) (Cash.L.negD _ _ _ q83 q96)
     have q102 := fun (q72 : Cash.L.D q74 (nat_lit 5)) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q80 (@Cash.L.linkOne ℝ q9 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ q77 _ _ _ (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)
       (@Cash.Proof.aj ℝ _ _ q77)) (@Cash.Proof.azr ℝ _ _) 6 1 _ _ (@Cash.L.negD ℝ _ q74 _ 5 (@Cash.Proof.both ℝ _ _ _ _ q77 _ _ _ q75 (@Cash.Proof.cLeaf ℝ _ q73 _ _ rfl) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) q72) q81 q100
       (@Cash.L.topD ℝ _ _) rfl
     have q103 := @Cash.Proof.cLeaf ℝ q9 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q104 := @Cash.Proof.cLeaf ℝ q9 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q105 := Cash.Proof.both _ _ _ _ _ _ _ q103 q104 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q106 := @Cash.Proof.cLeaf ℝ q9 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q107 := @Cash.Proof.cLeaf ℝ q9 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q108 := Cash.Proof.both _ _ _ _ _ _ _ q106 q107 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q109 := @Cash.Proof.cLeaf ℝ q9 q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q110 := Cash.Proof.both _ _ _ _ _ _ _ q53 q109 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     let q111 := Cash.Proof.node q39 q19
     let q112 := Cash.Proof.node q21 q42
     have q113 := @Cash.Proof.both ℝ _ (Cash.Proof.node q16 q40) (Cash.Proof.node q41 q23) q111 q112 Cash.Proof.z Cash.Proof.z Cash.Proof.z q108 q110 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q114 := Cash.Proof.both _ _ _ _ _ _ _ q105 q113 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q115 := @Cash.Proof.cLeaf ℝ q9 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q116 := Cash.Proof.both _ _ _ _ _ _ _ q115 q55 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q117 := @Cash.Proof.cLeaf ℝ q9 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q118 := Cash.Proof.both _ _ _ _ _ _ _ q61 q117 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q119 := @Cash.Proof.cLeaf ℝ q9 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q120 := @Cash.Proof.cLeaf ℝ q9 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q121 := Cash.Proof.both _ _ _ _ _ _ _ q119 q120 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q122 := @Cash.Proof.both ℝ _ q111 q112 (Cash.Proof.node q16 q40) (Cash.Proof.node q41 q23) Cash.Proof.z Cash.Proof.z Cash.Proof.z q118 q121 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q123 := Cash.Proof.both _ _ _ _ _ _ _ q116 q122 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q124 := @Cash.Proof.cLeaf ℝ q9 q10 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q125 := Cash.Proof.both _ _ _ _ _ _ _ q103 q124 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q126 := @Cash.Proof.cLeaf ℝ q9 q15 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q127 := Cash.Proof.both _ _ _ _ _ _ _ q126 q107 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q128 := @Cash.Proof.cLeaf ℝ q9 q17 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q129 := Cash.Proof.both _ _ _ _ _ _ _ q128 q109 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q130 := Cash.Proof.both _ _ _ _ _ _ _ q127 q129 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q131 := Cash.Proof.both _ _ _ _ _ _ _ q125 q130 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     let q133 := Cash.Proof.leaf ⟨2, 0, 0⟩ q17
     have q134 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q28 rfl
     have q135 := Cash.Proof.mulL _ _ _ _ _ _ q27 q134 (@Cash.Proof.ajs ℝ _ q48 _)
     have q136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q9 q17) rfl
     have q137 := Cash.Proof.mulR _ _ _ _ _ _ q36 q136 (@Cash.Proof.aj ℝ q9 q39 q21)
     have q138 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q31 rfl
     have q139 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q33 rfl
     have q140 := Cash.Proof.mulR _ _ _ _ _ _ q138 q139 (@Cash.Proof.ajs ℝ _ _ _)
     let q141 := Cash.Proof.leaf ⟨1, 0, 1⟩ q18
     let q142 := Cash.Proof.leaf ⟨1, 0, 1⟩ q22
     let q143 := Cash.Proof.node q39 q141
     let q144 := Cash.Proof.node q21 q142
     have q145 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q39 q141) (@Cash.Proof.aj ℝ q9 q21 q142) (@Cash.Proof.aj ℝ q9 q143 q144)
     let q146 := Cash.Proof.leaf ⟨0, 1, 1⟩ q11
     let q147 := Cash.Proof.node q146 q48
     have q148 := @Cash.Proof.aj ℝ q9 q147 (Cash.Proof.node q143 q144)
     have q149 := Cash.Proof.mulR _ _ _ _ _ _ q135 (Cash.Proof.mulL _ _ _ _ _ _ q137 q140 q145) q148
     have q150 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normNeg ℝ _ q4 _ _ q57 (@Cash.Proof.both ℝ _ q13 q16 q48 q39 _ _ _ q104 q106 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)))
       (@Cash.Proof.both ℝ _ q48 q39 q13 q16 _ _ _ q55 q61 (@Cash.Proof.azl ℝ q9 Cash.Proof.z))) (@Cash.Proof.right1 ℝ _ q13 q16 q41 _ _ (@Cash.Proof.ajs ℝ _ q41 q16) (@Cash.Proof.aj ℝ _ q13 _))
     have q151 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q150 (And.left q50)
     have q152 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ q13 _ q48 _ _ _ _ q104 (@Cash.Proof.both ℝ _ q16 q41 q39 q21 _ _ _ q106 q53 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) (Cash.L.packD _ _ q151)
     have q153 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q15) rfl
     have q154 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q18) rfl
     have q155 := Cash.Proof.mulL _ _ _ _ _ _ q153 q154 (@Cash.Proof.aj ℝ q9 q39 q141)
     have q156 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q17) rfl
     have q157 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q22) rfl
     have q158 := Cash.Proof.mulL _ _ _ _ _ _ q156 q157 (@Cash.Proof.aj ℝ q9 q21 q142)
     have q159 := Cash.Proof.mulL _ _ _ _ _ _ q155 q158 (@Cash.Proof.aj ℝ q9 q143 q144)
     have q160 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q11) rfl
     have q161 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q10) rfl
     have q162 := Cash.Proof.mulL _ _ _ _ _ _ q160 q161 (@Cash.Proof.aj ℝ q9 q146 q48)
     have q165 := fun (q132 : Cash.L.D (Cash.Proof.node (Cash.Proof.node q12 (Cash.Proof.leaf ⟨0, 2, 0⟩ q10)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q15) q40) (Cash.Proof.node q133 q23))) 1) =>
       have q163 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q162 q159 q148) (@Cash.L.negD ℝ _ _ _ 1 q131 q132) :); (Cash.L.Product.conflict _ _ _ q149 _ 6 _ q96 q152 q163 rfl :)
     let q166 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
     let q167 := Cash.Proof.leaf ⟨0, 2, 0⟩ q17
     have q168 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node (Cash.Proof.node q166 (Cash.Proof.leaf ⟨2, 0, 0⟩ q10)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ q15) q19) (Cash.Proof.node q167 q42))) Cash.Proof.Kind.ge
       (Cash.L.negD _ _ _ q131 (Cash.L.refute _ _ q165))
     have q169 := Cash.Proof.hmul _ _ _ _ _ q168 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q162 q159 q148)
     let q171 := q6⁻¹
     let q172 := Cash.Proof.pre q171 1 Cash.Proof.eps
     let q173 := Cash.Proof.pre (Nat.cast n) 1 q172
     let q174 := Cash.Proof.pre (rexp w) 1 q173
     let q175 := Cash.Proof.leaf ⟨1, 0, 0⟩ q174
     let q176 := Cash.Proof.pre (rexp w) 1 q172
     let q177 := Cash.Proof.leaf ⟨0, 1, 0⟩ q176
     let q178 := Cash.Proof.node q177 q133
     have q179 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q172)
     have q180 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (rexp w) _ _ _ 1 q179) rfl
     have q181 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) q33 rfl
     have q182 := Cash.Proof.mulR _ _ _ _ _ _ q180 q181 (@Cash.Proof.aj ℝ _ _ _)
     have q183 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q176) rfl
     have q184 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q9 q17) rfl
     have q185 := Cash.Proof.mulR _ _ _ _ _ _ q183 q184 (@Cash.Proof.aj ℝ _ _ q167)
     let q186 := Cash.Proof.leaf ⟨1, 0, 0⟩ q176
     let q187 := Cash.Proof.node q186 q167
     let q188 := Cash.Proof.leaf ⟨0, 1, 0⟩ q174
     let q189 := Cash.Proof.node q188 (Cash.Proof.leaf ⟨2, 0, 0⟩ q18)
     have q190 := Cash.Proof.mulL _ _ _ _ _ _ q185 q182 (@Cash.Proof.ajs ℝ q9 q187 q189)
     have q191 := Cash.Proof.preL (rexp w) _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q172)
     have q192 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q191 rfl
     have q193 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (rexp w)) (@Cash.Proof.normAtom ℝ q9 q171) q192
     have q194 := Eq.trans (@Cash.Rules.div_rule ℝ q9 (rexp w) q6) q193
     have q195 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q9 2) q93
     have q196 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q176) rfl
     have q197 := Eq.trans (@Cash.Rules.div_rule ℝ q9 (rexp w / q6) 2) (Cash.Proof.normMul _ _ _ _ _ q194 q195 q196)
     have q198 := @Cash.Proof.cLeaf ℝ q9 q176 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q199 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q5) (Cash.Proof.normNeg _ _ _ q197 q198) (@Cash.Proof.ajs ℝ _ q41 _)
     have q201 := @Cash.Proof.cLeaf ℝ q9 q176 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q202 := Cash.Proof.both _ _ _ _ _ _ _ q201 q53 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q203 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q176) rfl
     have q204 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q9 q17) rfl
     have q205 := Cash.Proof.mulL _ _ _ _ _ _ q203 q204 (@Cash.Proof.aj ℝ q9 q186 q167)
     have q207 := @Cash.Proof.cLeaf ℝ q9 q176 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q208 := Cash.Proof.both _ _ _ _ _ _ _ q207 q128 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q209 := @Cash.Proof.cLeaf ℝ q9 q174 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q210 := @Cash.Proof.cLeaf ℝ q9 q18 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q211 := Cash.Proof.both _ _ _ _ _ _ _ q209 q210 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q212 := Cash.Proof.both _ _ _ _ _ _ _ q211 q208 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q216 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q9 q174) rfl
     have q217 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q18) rfl
     have q218 := Cash.Proof.mulL _ _ _ _ _ _ q216 q217 (@Cash.Proof.aj ℝ _ _ q141)
     have q219 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q9 q176) rfl
     have q220 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q17) rfl
     have q221 := Cash.Proof.mulL _ _ _ _ _ _ q219 q220 (@Cash.Proof.aj ℝ _ _ _)
     let q222 := Cash.Proof.leaf ⟨0, 1, 3⟩ q174
     let q223 := Cash.Proof.leaf ⟨1, 0, 3⟩ q176
     have q224 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q222 q141) (Cash.Proof.node q223 (Cash.Proof.leaf ⟨0, 1, 1⟩ q17))
     have q226 := @Cash.Proof.aLeaf ℝ q9 q18 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
     let q227 := Cash.Proof.node q39 q222
     have q228 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q39 q222) q226 (@Cash.Proof.aj ℝ q9 q227 q19)
     have q229 := @Cash.Proof.aLeaf ℝ q9 q17 (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨0, 3, 1⟩) rfl
     let q230 := Cash.Proof.leaf ⟨0, 3, 1⟩ q17
     have q231 := Cash.Proof.left0 _ _ _ _ _ q229 (@Cash.Proof.aj ℝ q9 q230 q142)
     let q232 := Cash.Proof.node q230 q142
     have q233 := Cash.Proof.right1 _ _ _ _ _ q231 (@Cash.Proof.aj ℝ q9 q223 q232)
     let q234 := Cash.Proof.node q227 q19
     let q235 := Cash.Proof.node q223 q232
     have q236 := Cash.Proof.both _ _ _ _ _ _ _ q228 q233 (@Cash.Proof.aj ℝ q9 q234 q235)
     have q237 := @Cash.Proof.aj ℝ q9 q147 (Cash.Proof.node q234 q235)
     have q239 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q9 2) q93
     let q240 := Cash.Proof.pre (rexp w) 1 Cash.Proof.eps
     have q241 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q240) rfl
     have q242 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (rexp w)) q239 q241
     have q243 := Eq.trans (@Cash.Rules.div_rule ℝ q9 (rexp w) 2) q242
     let q244 := DFunLike.coe (har σ) (f ⟨i, lt⟩)
     let q245 := Cash.Proof.pre |q244| 1 Cash.Proof.eps
     have q246 := @Cash.Proof.cLeaf ℝ q9 q245 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q247 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 (|q244|)) q246
     let q248 := Cash.Proof.leaf ⟨0, 1, 0⟩ q245
     have q249 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 1⟩ q240) q248
     have q250 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q243 q247 q249) (h (⟨i, lt⟩) σ)
     have q251 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q240) rfl
     have q252 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q9 q245) rfl
     have q253 := Cash.Proof.mulL _ _ _ _ _ _ q251 q252 (@Cash.Proof.aj ℝ _ _ _)
     have q254 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) q253 (Cash.L.packD _ _ q250)
     let q255 := Cash.Proof.leaf ⟨1, 0, 0⟩ q240
     have q256 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node q255 (Cash.Proof.leaf ⟨0, 2, 0⟩ q245)) Cash.Proof.Kind.ge q254
     have q257 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q9 q240) rfl
     have q258 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q245) rfl
     have q259 := Cash.Proof.mulL _ _ _ _ _ _ q257 q258 (@Cash.Proof.aj ℝ _ _ _)
     have q260 := Cash.Proof.hmul _ _ _ _ _ q256 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 3⟩) rfl) q259
     let q262 := Cash.Proof.node q175 (Cash.Proof.node q177 (Cash.Proof.leaf ⟨0, 1, 0⟩ q240))
     have q263 := Cash.Proof.preL (rexp w) _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q173)
     have q264 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q263 rfl
     have q265 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q240) rfl
     have q266 := Cash.Proof.mulR _ _ _ _ _ _ q265 q192 (@Cash.Proof.ajs ℝ q9 q255 q186)
     have q267 := @Cash.Proof.ajs ℝ q9 (Cash.Proof.node q186 q255) q188
     have q269 := And.right (And.right (@Cash.Rules.inv_rule ℝ q9 q6))
     have q271 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q272 := Cash.Proof.both _ _ _ _ _ _ _ q271 q85 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q273 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q9) (Cash.Proof.normNeg _ _ _ q79 q272) (@Cash.Proof.azl ℝ q9 q74)
     have q275 := @Cash.L.weaken ℝ _ q74 2 3 rfl (Cash.L.refute _ _ q102)
     have q277 := fun (q270 : q6 = 0) => have q274 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q273 q270 :); have q276 := (Cash.L.intersect _ 4 _ (Cash.L.packD _ _ q274) q275 :); (Cash.L.botD _ q276 :)
     have q279 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q9 q172) rfl
     have q280 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q179 rfl
     have q281 := Cash.Proof.mulL _ _ _ _ _ _ q279 q280 (@Cash.Proof.aj ℝ _ _ _)
     have q282 := Cash.Proof.normMul _ _ _ _ _ q79 (@Cash.Proof.normAtom ℝ q9 q171) q281
     have q283 := @Cash.Proof.cLeaf ℝ q9 q172 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q284 := @Cash.Proof.cLeaf ℝ q9 q173 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q285 := Cash.Proof.both _ _ _ _ _ _ _ q283 q284 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q286 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q9) (Cash.Proof.normNeg _ _ _ q282 q285) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q290 := fun (q268 : Cash.L.D (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q172)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q173)) 3) => have q289 := (fun (q278 : q6 * q171 = 1) =>
       have q287 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q286 q278 :); have q288 := (Cash.L.intersect _ 4 _ (Cash.L.packD _ _ q287) q268 :); (Cash.L.botD _ q288 :) :); (Or.elim (And.right (And.right q269)) q277 q289 :)
     have q291 := @Cash.Proof.cLeaf ℝ q9 q240 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q292 := Cash.Proof.both _ _ _ _ _ _ _ q207 q291 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q293 := @Cash.Proof.both ℝ _ q175 (Cash.Proof.node q177 (Cash.Proof.leaf ⟨0, 1, 0⟩ q240)) q188 (Cash.Proof.node q186 q255) Cash.Proof.z Cash.Proof.z Cash.Proof.z q209 q292 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q295 := fun (q261 : Cash.L.D q262 3) => Cash.L.Product.conflict _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q266 q264 q267) _ _ 3 (@Cash.L.topD ℝ q9 q255) (Cash.L.refute _ _ q290) (Cash.L.negD _ _ _ q293 q261) rfl
     have q296 := @Cash.L.unpackD ℝ q9 q262 Cash.Proof.Kind.eq (Cash.L.refute _ _ q295)
     have q297 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q9 q174) rfl
     have q298 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q9 q176) rfl
     have q299 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q9 q240) rfl
     have q300 := Cash.Proof.mulL _ _ _ _ _ _ q298 q299 (@Cash.Proof.aj ℝ _ _ _)
     let q301 := Cash.Proof.leaf ⟨1, 0, 3⟩ q174
     let q302 := Cash.Proof.leaf ⟨0, 1, 3⟩ q176
     have q303 := @Cash.Proof.aj ℝ q9 q301 (Cash.Proof.node q302 (Cash.Proof.leaf ⟨0, 1, 3⟩ q240))
     have q304 := Cash.Proof.heqMul _ _ _ q296 (Cash.Proof.mulL _ _ _ _ _ _ q297 q300 q303)
     have q305 := @Cash.Proof.cLeaf ℝ q9 q240 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
     let q306 := Cash.Proof.leaf ⟨0, 1, 1⟩ q245
     have q307 := Cash.Proof.left0 _ _ _ _ _ q305 (@Cash.Proof.azl ℝ q9 q306)
     have q308 := Cash.Proof.right1 _ _ _ _ _ q307 (@Cash.Proof.aj ℝ q9 q302 q306)
     have q309 := @Cash.Proof.aj ℝ q9 q301 (Cash.Proof.node q302 q306)
     have q310 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q260 q304 (Cash.Proof.right1 _ _ _ _ _ q308 q309)
     have q311 := @Cash.Proof.cLeaf ℝ q9 q176 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q312 := @Cash.Proof.cLeaf ℝ q9 q17 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q313 := Cash.Proof.both _ _ _ _ _ _ _ q311 q312 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q315 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q17) rfl
     have q316 := Cash.Proof.mulL _ _ _ _ _ _ q298 q315 (@Cash.Proof.aj ℝ _ q302 _)
     have q318 := And.left (And.right (@Cash.Rules.abs_rule ℝ q9 q244))
     let q319 := Cash.Proof.pre q244 1 Cash.Proof.eps
     have q320 := @Cash.Proof.cLeaf ℝ q9 q319 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q321 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q244) q320
     let q322 := Cash.Proof.leaf ⟨1, 0, 0⟩ q245
     let q323 := Cash.Proof.leaf ⟨0, 1, 0⟩ q319
     have q324 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (|q244|)) q321 (@Cash.Proof.ajs ℝ q9 q322 q323)
     have q325 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q324 q318
     have q326 := @Cash.Proof.cLeaf ℝ q9 q319 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q327 := Cash.Proof.leaf ⟨1, 0, 0⟩ q319
     have q328 := @Cash.Proof.both ℝ _ q323 q322 q327 q248 Cash.Proof.z Cash.Proof.z Cash.Proof.z q326 q246 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q329 := @Cash.Proof.cLeaf ℝ q9 q245 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q330 := Cash.Proof.both _ _ _ _ _ _ _ q320 q329 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q331 := Cash.L.negD _ _ 6 q330 (Cash.L.negD _ _ 5 q328 (Cash.L.packD _ _ q325))
     have q332 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node q323 q322) Cash.Proof.Kind.ge q331
     have q333 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q319) (@Eq.refl Bool true)
     have q334 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q245) rfl
     let q335 := Cash.Proof.leaf ⟨1, 0, 1⟩ q245
     have q336 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 1, 1⟩ q319) q335
     have q337 := Cash.Proof.hmul _ _ _ _ _ q332 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q333 q334 q336)
     have q338 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
     have q339 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (Nat.cast n)) (@Cash.Proof.normAtom ℝ q9 q2) q338
     have q340 := @Cash.Proof.normAdd ℝ _ (Nat.cast n * q2) q244 q42 q327 (Cash.Proof.node q327 q42) q339 (@Cash.Proof.normAtom ℝ q9 q244) (@Cash.Proof.ajs ℝ q9 q42 q327)
     have q341 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
     have q342 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (Nat.cast n)) (@Cash.Proof.normAtom ℝ q9 q3) q341
     let q343 := Cash.Proof.node q327 q166
     have q344 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q327 q166) (@Cash.Proof.aj ℝ q9 q343 q42)
     have q345 := Cash.Proof.normSub _ _ _ _ _ q340 (Cash.Proof.normNeg _ _ _ q342 q103) q344
     have q346 := Cash.Proof.normNeg _ _ _ q345 (@Cash.Proof.both ℝ _ q343 q42 _ q23 _ _ _ (@Cash.Proof.both ℝ _ q327 q166 q323 q12 _ _ _ q320 q115 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) q120 (@Cash.Proof.azl ℝ q9 Cash.Proof.z))
     have q347 := Cash.Proof.normNeg _ _ _ q346 (@Cash.Proof.both ℝ _ _ q23 q343 q42 _ _ _ (@Cash.Proof.both ℝ _ q323 q12 q327 q166 _ _ _ q326 q103 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) q109 (@Cash.Proof.azl ℝ q9 Cash.Proof.z))
     let q348 := Nat.cast n * q2 + q244 - Nat.cast n * q3
     let q349 := |q348|
     let q350 := Cash.Proof.pre q349 1 Cash.Proof.eps
     let q351 := Cash.Proof.leaf ⟨1, 0, 0⟩ q350
     have q352 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q343 q351) q42
     have q353 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q351 q343) q352
     have q354 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q349) q347 q353
     have q355 := @And.right (0 ≤ |q348|) (q348 ≤ |q348| ∧ -q348 ≤ |q348| ∧ (|q348| = q348 ∨ |q348| = -q348)) (@Cash.Rules.abs_rule ℝ q9 q348)
     have q356 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q354 (And.left (And.right q355))
     have q357 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q350) rfl
     have q358 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q319) rfl
     let q359 := Cash.Proof.leaf ⟨1, 0, 1⟩ q319
     have q360 := Cash.Proof.mulL _ _ _ _ _ _ q358 q160 (@Cash.Proof.aj ℝ q9 q359 q146)
     let q361 := Cash.Proof.node q359 q146
     let q362 := Cash.Proof.leaf ⟨1, 0, 1⟩ q350
     have q363 := Cash.Proof.mulL _ _ _ _ _ _ q360 q357 (@Cash.Proof.aj ℝ q9 q361 q362)
     have q364 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q361 q362) q142
     have q365 := Cash.Proof.hmul _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q356)) (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q363 q157 q364)
     have q366 := @Cash.Proof.cLeaf ℝ q9 q350 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q367 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q349) q366
     let q368 := Cash.Proof.leaf ⟨1, 0, 1⟩ q176
     let q369 := Cash.Proof.leaf ⟨0, 1, 0⟩ q350
     have q370 := Cash.Proof.normSub _ _ _ _ _ q197 q367 (@Cash.Proof.ajs ℝ q9 q368 q369)
     have q371 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q370 ih
     have q372 := @Cash.Proof.cLeaf ℝ q9 q350 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q373 := Cash.Proof.both _ _ _ _ _ _ _ q372 q198 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q374 := Cash.Proof.both _ _ _ _ _ _ _ q366 q201 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q375 := Cash.L.negD _ _ 6 q374 (Cash.L.negD _ _ 5 q373 (Cash.L.packD _ _ q371))
     have q376 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node q369 q368) Cash.Proof.Kind.ge q375
     have q377 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q350) rfl
     have q378 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q9 q176) rfl
     have q379 := Cash.Proof.mulL _ _ _ _ _ _ q377 q378 (@Cash.Proof.aj ℝ _ _ q223)
     have q380 := Cash.Proof.hmul _ _ _ _ _ q376 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) q379
     have q381 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q365 q380 (@Cash.Proof.both ℝ _ _ q142 _ q223 q361 _ _ (@Cash.Proof.left1 ℝ _ q361 q362 _ _ q361 (@Cash.Proof.cLeaf ℝ _ q350 _ _ (@Eq.refl Bool true))
       (@Cash.Proof.azr ℝ _ q361)) (@Cash.Proof.ajs ℝ _ q142 q223) (@Cash.Proof.aj ℝ _ q361 _))
     have q382 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q337 q381 (@Cash.Proof.both ℝ _ _ q335 q361 _ q146 _ _ (@Cash.Proof.right0 ℝ _ q359 q146 _ _ q146 (@Cash.Proof.cLeaf ℝ _ q319 _ _ (@Eq.refl Bool true))
       (@Cash.Proof.azl ℝ _ q146)) (@Cash.Proof.right1 ℝ _ q223 q142 q335 _ _ (@Cash.Proof.aj ℝ _ q335 q142) (@Cash.Proof.aj ℝ _ q223 _)) (@Cash.Proof.aj ℝ _ q146 _))
     have q383 := @Cash.Proof.cLeaf ℝ q9 q176 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
     let q384 := Cash.Proof.leaf ⟨1, 0, 1⟩ q17
     let q385 := Cash.Proof.node q384 q335
     have q386 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q384 q335) (@Cash.Proof.aj ℝ q9 q385 q142)
     let q387 := Cash.Proof.node q385 q142
     have q388 := Cash.Proof.both _ _ _ _ _ _ _ q383 q386 (@Cash.Proof.azl ℝ q9 q387)
     have q389 := Cash.Proof.right1 _ _ _ _ _ q388 (@Cash.Proof.aj ℝ q9 q146 q387)
     have q391 := @Cash.Proof.cLeaf ℝ q9 q245 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q392 := @Cash.Proof.right1 ℝ _ q384 q335 q306 Cash.Proof.z q384 q391 (@Cash.Proof.azr ℝ q9 q384)
     let q393 := Cash.Proof.node q384 q142
     have q394 := @Cash.Proof.right0 ℝ _ q385 q142 q306 q384 q393 q392 (@Cash.Proof.aj ℝ q9 q384 q142)
     have q395 := Cash.Proof.left1 _ _ _ _ _ q394 (@Cash.Proof.aj ℝ q9 q302 q393)
     let q396 := Cash.Proof.node q302 q393
     have q397 := Cash.Proof.left1 _ _ _ _ _ q395 (@Cash.Proof.aj ℝ q9 q301 q396)
     have q398 := @Cash.Proof.aj ℝ q9 q146 (Cash.Proof.node q301 q396)
     have q400 := @Cash.Proof.cLeaf ℝ q9 q174 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
     have q401 := Cash.Proof.left1 _ _ _ _ _ q400 (@Cash.Proof.azr ℝ q9 q39)
     have q402 := @Cash.Proof.left0 ℝ _ q227 q19 q301 q39 q111 q401 (@Cash.Proof.aj ℝ q9 q39 q19)
     have q403 := @Cash.Proof.cLeaf ℝ q9 q176 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
     have q404 := @Cash.Proof.aLeaf ℝ q9 q17 (⟨0, 3, 1⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) rfl
     have q405 := @Cash.Proof.aLeaf ℝ q9 q22 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
     have q406 := Cash.Proof.both _ _ _ _ _ _ _ q404 q405 (@Cash.Proof.aj ℝ q9 q21 q42)
     have q407 := @Cash.Proof.both ℝ _ q223 q232 q302 q393 Cash.Proof.z q112 q112 q403 q406 (@Cash.Proof.azl ℝ q9 q112)
     have q408 := @Cash.Proof.both ℝ _ q234 q235 q301 q396 q111 q112 (Cash.Proof.node q111 q112) q402 q407 (@Cash.Proof.aj ℝ q9 q111 q112)
     have q409 := @Cash.Proof.aLeaf ℝ q9 q11 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
     have q410 := Cash.Proof.left0 _ _ _ _ _ q409 (@Cash.Proof.aj ℝ q9 q166 q48)
     let q411 := Cash.Proof.node q166 q48
     have q412 := @Cash.Proof.aj ℝ q9 q411 (Cash.Proof.node q111 q112)
     have q425 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q11) rfl
     have q426 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q10) rfl
     have q427 := Cash.Proof.mulL _ _ _ _ _ _ q425 q426 (@Cash.Proof.aj ℝ q9 q166 q48)
     have q428 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q15) rfl
     have q429 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q18) rfl
     have q430 := Cash.Proof.mulL _ _ _ _ _ _ q428 q429 (@Cash.Proof.aj ℝ q9 q39 q40)
     have q431 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q17) rfl
     have q432 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q22) rfl
     have q433 := Cash.Proof.mulL _ _ _ _ _ _ q431 q432 (@Cash.Proof.aj ℝ q9 q41 q42)
     have q434 := @Cash.Proof.mulL ℝ _ q20 q24 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q43 q44 (Cash.Proof.node q43 q44) q430 q433 (@Cash.Proof.aj ℝ q9 q43 q44)
     have q435 := @Cash.Proof.aj ℝ q9 q411 (Cash.Proof.node q43 q44)
     have q437 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q174) rfl
     have q438 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q18) rfl
     have q439 := Cash.Proof.mulL _ _ _ _ _ _ q437 q438 (@Cash.Proof.aj ℝ _ _ q19)
     have q440 := Cash.Proof.mulL _ _ _ _ _ _ q196 q156 (@Cash.Proof.aj ℝ q9 q368 q21)
     have q441 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q174) q19) (Cash.Proof.node q368 q21)
     have q443 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q174) rfl
     have q444 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q176) rfl
     have q445 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q240) rfl
     have q446 := Cash.Proof.mulL _ _ _ _ _ _ q444 q445 (@Cash.Proof.aj ℝ _ _ _)
     let q447 := Cash.Proof.leaf ⟨1, 0, 1⟩ q174
     let q448 := Cash.Proof.leaf ⟨0, 1, 1⟩ q176
     have q449 := @Cash.Proof.aj ℝ q9 q447 (Cash.Proof.node q448 (Cash.Proof.leaf ⟨0, 1, 1⟩ q240))
     have q450 := Cash.Proof.heqMul _ _ _ q296 (Cash.Proof.mulL _ _ _ _ _ _ q443 q446 q449)
     have q451 := @Cash.Proof.cLeaf ℝ q9 q240 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q452 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 1⟩ q240) q248 (Cash.Proof.leaf ⟨0, 1, 1⟩ q240) Cash.Proof.z q248 q451 (@Cash.Proof.azl ℝ q9 q248)
     have q453 := @Cash.Proof.right1 ℝ _ q448 (Cash.Proof.leaf ⟨0, 1, 1⟩ q240) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q240) q248) q248 (Cash.Proof.node q448 q248) q452 (@Cash.Proof.aj ℝ q9 q448 q248)
     have q454 := @Cash.Proof.aj ℝ q9 q447 (Cash.Proof.node q448 q248)
     have q455 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q245) rfl
     have q456 := Cash.Proof.hmul _ _ _ _ _ q256 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q241 q455 q249)
     have q457 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q456 q450 (Cash.Proof.right1 _ _ _ _ _ q453 q454)
     have q458 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q349 q348 q351 _ _ (@Cash.Proof.normAtom ℝ q9 q349) q346 (@Cash.Proof.right0 ℝ _ _ q23 q351 _ _ (@Cash.Proof.ajs ℝ _ q351 _) (@Cash.Proof.aj ℝ _ _ q23)))
       (And.left q355)
     have q459 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ q23 _ q42 _ _ _ (@Cash.Proof.both ℝ _ _ q351 q343 q369 _ _ _ (@Cash.Proof.both ℝ _ q323 q12 q327 q166 _ _ _ q326 q103 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) q366
       (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) q109 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) (Cash.L.packD _ _ q458)
     have q460 := Cash.L.negD _ _ 6 (@Cash.Proof.both ℝ _ _ q42 _ q23 _ _ _ (@Cash.Proof.both ℝ _ q343 q369 _ q351 _ _ _ (@Cash.Proof.both ℝ _ q327 q166 q323 q12 _ _ _ q320 q115 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) q372
       (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) q120 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) q459
     let q461 := Cash.Proof.node (Cash.Proof.node q323 q12) q351
     have q462 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node q461 q23) Cash.Proof.Kind.ge q460
     let q463 := Cash.Proof.node q248 q23
     have q464 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q248 q23) (@Cash.Proof.aj ℝ q9 q448 q463)
     let q465 := Cash.Proof.node q448 q463
     have q466 := Cash.Proof.left1 _ _ _ _ _ q464 (@Cash.Proof.aj ℝ q9 q447 q465)
     have q467 := @Cash.Proof.aj ℝ q9 q461 (Cash.Proof.node q447 q465)
     have q468 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q457 q462 (Cash.Proof.right1 _ _ _ _ _ q466 q467)
     have q470 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q10) rfl
     have q471 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q15) rfl
     have q472 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q17) rfl
     have q473 := Cash.Proof.mulL _ _ _ _ _ _ q471 q472 (@Cash.Proof.aj ℝ q9 q16 q21)
     have q475 := And.right (And.right (@Cash.Rules.abs_rule ℝ q9 q244))
     have q476 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q322 q327 _ (@Cash.Proof.normAtom ℝ q9 (|q244|)) (@Cash.Proof.normNeg ℝ _ _ q323 q327 q321 q326) (@Cash.Proof.ajs ℝ _ q322 q327)) (And.left q475)
     have q477 := Cash.Proof.hadd _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q476)) q376 (@Cash.Proof.both ℝ _ q327 q322 q369 q368 _ _ _ (@Cash.Proof.aj ℝ _ q327 q369) (@Cash.Proof.ajs ℝ _ q322 q368) (@Cash.Proof.aj ℝ _ _ _))
     let q478 := Cash.Proof.node q369 q13
     have q479 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q13 q369) (@Cash.Proof.aj ℝ q9 q327 q478)
     let q480 := Cash.Proof.node q21 q322
     have q481 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q21 q322) (@Cash.Proof.aj ℝ q9 q368 q480)
     let q482 := Cash.Proof.node q368 q480
     have q483 := Cash.Proof.left1 _ _ _ _ _ q481 (@Cash.Proof.aj ℝ q9 q16 q482)
     let q484 := Cash.Proof.node q327 q478
     have q485 := @Cash.Proof.aj ℝ q9 q484 (Cash.Proof.node q16 q482)
     have q487 := @Cash.Proof.right0 ℝ _ q21 q322 q41 Cash.Proof.z q322 q53 (@Cash.Proof.azl ℝ q9 q322)
     have q488 := @Cash.Proof.both ℝ _ q448 q41 q368 q480 Cash.Proof.z q322 q322 q201 q487 (@Cash.Proof.azl ℝ q9 q322)
     have q489 := @Cash.Proof.right1 ℝ _ q16 q482 (Cash.Proof.node q448 q41) q322 (Cash.Proof.node q16 q322) q488 (@Cash.Proof.aj ℝ q9 q16 q322)
     have q490 := @Cash.Proof.aj ℝ q9 q484 (Cash.Proof.node q16 q322)
     have q491 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q17) rfl
     have q492 := Cash.Proof.mulL _ _ _ _ _ _ q444 q491 (@Cash.Proof.aj ℝ q9 q448 q41)
     have q495 := Cash.Proof.left0 _ _ _ _ _ q329 (@Cash.Proof.azl ℝ q9 q23)
     let q496 := Cash.Proof.node q448 q23
     have q497 := @Cash.Proof.left1 ℝ _ q448 q463 q322 q23 q496 q495 (@Cash.Proof.aj ℝ q9 q448 q23)
     let q498 := Cash.Proof.node q16 q447
     have q499 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q447 q16) q497 (@Cash.Proof.aj ℝ q9 q498 q496)
     have q500 := Cash.Proof.left0 _ _ _ _ _ q326 (@Cash.Proof.azl ℝ q9 q12)
     have q501 := @Cash.Proof.right0 ℝ _ q369 q13 q351 Cash.Proof.z q13 q366 (@Cash.Proof.azl ℝ q9 q13)
     have q502 := @Cash.Proof.both ℝ _ (Cash.Proof.node q323 q12) q351 q327 q478 q12 q13 q14 q500 q501 (@Cash.Proof.aj ℝ q9 q12 q13)
     have q503 := @Cash.Proof.aj ℝ q9 q14 (Cash.Proof.node q498 q496)
     have q505 := Cash.Proof.both _ _ _ _ _ _ _ q198 (@Cash.Proof.aj ℝ q9 q21 q23) (@Cash.Proof.azl ℝ q9 q24)
     have q506 := @Cash.Proof.cLeaf ℝ q9 q174 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q507 := @Cash.Proof.right1 ℝ _ q16 q447 (Cash.Proof.leaf ⟨0, 1, 1⟩ q174) Cash.Proof.z q16 q506 (@Cash.Proof.azr ℝ q9 q16)
     have q508 := Cash.Proof.left0 _ _ _ _ _ q507 (@Cash.Proof.aj ℝ q9 q16 q19)
     have q509 := Cash.Proof.both _ _ _ _ _ _ _ q508 q505 (@Cash.Proof.aj ℝ q9 q20 q24)
     have q510 := @Cash.Proof.right1 ℝ _ q14 (Cash.Proof.node q498 q496) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q174) q19) (Cash.Proof.node q368 q21)) q25 q26 q509 (@Cash.Proof.aj ℝ q9 q14 q25)
     have q513 := fun (q1 : ¬q5 ≤ rexp w / q6 / 2) => have q200 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q199 (@Cash.Proof.negLE ℝ _ q5 _ q1) :); have q206 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) q205
       (Cash.L.negD _ _ 1 q202 (Cash.L.packD _ _ q200)) :); have q214 := (fun (q170 : Cash.L.D (Cash.Proof.node (Cash.Proof.node q175 (Cash.Proof.leaf ⟨0, 2, 0⟩ q18)) q178) 5) => Cash.L.Product.conflict _ _ _ q190 _ _ 6
       (Cash.L.refute _ _ q102) q206 (Cash.L.negD _ _ _ q212 q170) rfl :); have q215 := (@Cash.L.unpackD ℝ q9 (Cash.Proof.node q189 q187) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q212 (Cash.L.refute _ _ q214)) :);
       have q225 := (Cash.Proof.hmul _ _ _ _ _ q215 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q218 q221 q224) :); have q238 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q169 q225
       (Cash.Proof.left1 _ _ _ _ _ q236 q237) :); have q314 := (@Cash.L.unpackD ℝ q9 q178 Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q313 q206) :); have q317 := (Cash.Proof.hmul _ _ _ _ _ q314 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 3⟩) rfl) q316 :);
       have q390 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q317 q382 q389 :); have q399 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q310 q390 (Cash.Proof.right1 _ _ _ _ _ q397 q398) :);
       have q413 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q238 q399 (Cash.Proof.both _ _ _ _ _ _ _ q410 q408 q412) :); have q414 := (Cash.L.negD _ _ 1 q123 (Cash.L.packD _ Cash.Proof.Kind.gt q413) :);
       have q416 := (fun (q69 : Cash.L.D q70 5) => Cash.L.Product.conflict _ _ _ q71 _ _ 1 (Cash.L.refute _ _ q102) q69 (Cash.L.negD _ _ 2 q114 q414) rfl :); have q417 := (@Cash.L.weaken ℝ _ q70 2 3 rfl (Cash.L.refute _ _ q416) :);
       have q419 := (fun (q66 : q52 = -q4) => have q68 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q67 q66 :); have q418 := (Cash.L.intersect _ 4 _ (Cash.L.packD _ _ q68) q417 :); (Cash.L.botD _ q418 :) :); have q420 := (fun
       (q47 : Cash.L.D q49 3) => have q65 := (fun (q51 : q52 = q4) => have q60 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q57 q54 q59) q51 :); have q64 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q60)
       (Cash.L.negD _ _ _ q63 q47) :); (Cash.L.botD _ q64 :) :); (Or.elim (And.right q50) q65 q419 :) :); have q423 := (fun (q8 : Cash.L.D q26 3) => have q421 := (Cash.L.negD _ _ _ (@Cash.Proof.both ℝ _ q14 q25 q411 _ _ _ _ q105
       (@Cash.Proof.both ℝ _ q20 q24 q43 q44 _ _ _ (@Cash.Proof.both ℝ _ q16 q19 q39 q40 _ _ _ q106 q117 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) (@Cash.Proof.both ℝ _ q21 q23 q41 q42 _ _ _ q119 q109 (@Cash.Proof.azl ℝ q9 Cash.Proof.z))
       (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) q8 :); (Cash.L.Product.conflict _ _ _ q46 _ _ 3 (@Cash.L.topD ℝ _ _) (Cash.L.refute _ _ q420) q421 rfl :) :);
       have q424 := (@Cash.L.unpackD ℝ q9 q26 Cash.Proof.Kind.eq (Cash.L.refute _ _ q423) :); have q436 := (Cash.Proof.heqMul _ _ _ q424 (Cash.Proof.mulL _ _ _ _ _ _ q427 q434 q435) :); have q442 := (Cash.Proof.hmul _ _ _ _ _ q215
       (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q439 q440 q441) :); have q469 := (@Cash.L.unpackD ℝ q9 q49 Cash.Proof.Kind.eq (Cash.L.refute _ _ q420) :); have q474 := (Cash.Proof.heqMul _ _ _ q469
       (Cash.Proof.mulL _ _ _ _ _ _ q470 q473 q58) :); have q486 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q474 q477 (Cash.Proof.both _ _ _ _ _ _ _ q479 q483 q485) :); have q493 := (Cash.Proof.hmul _ _ _ _ _ q314 (@Cash.Proof.hpos ℝ q9
       (⟨1, 0, 1⟩) rfl) q492 :); have q494 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q493 q486 (Cash.Proof.right1 _ _ _ _ _ q489 q490) :);
       have q504 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q468 q494 (Cash.Proof.both _ _ _ _ _ _ _ q502 q499 q503) :); have q511 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q442 q504 q510 :);
       have q512 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q436 q511 (@Cash.Proof.both ℝ _ q411 _ q14 q25 _ _ _ q116 (@Cash.Proof.both ℝ _ q43 q44 q20 q24 _ _ _ (@Cash.Proof.both ℝ _ q39 q40 q16 q19 _ _ _ q61 q107
       (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) (@Cash.Proof.both ℝ _ q41 q42 q21 q23 _ _ _ q53 q120 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) :); (Cash.Proof.hfalse q512 :)
     exact Classical.byContradiction q513)

omit [NumberField K] in
theorem last : Encoder.Cube (w + k * log n) (roll n f k) := by
  intro σ
  have i := close p h (Nat.zero_le _) σ
  rw [roll,map_zero,mirror,pow_zero,mul_one] at i
  rw [exp_add, exp_nat_mul, exp_log (by (set_option backward.isDefEq.respectTransparency false in
                                         let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                         let q3 : ℝ := Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps
                                         let q4 := Cash.Proof.leaf ⟨1, 0, 0⟩ q3
                                         have q5 := @Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                         have q6 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q7 := Cash.Proof.left0 _ _ _ _ _ q6 (@Cash.Proof.azl ℝ q2 q4)
                                         have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                         have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q8 (@Cash.Proof.azr ℝ q2 q4)
                                         have q10 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 (@Cash.Rules.natNonneg ℝ q2 n)
                                         have q11 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q12 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q12
                                         have q14 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                                         have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q13 q14
                                         have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                         have q19 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl)
                                         have q20 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q18 q19
                                         have q21 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q22 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                         have q23 := Cash.Proof.both _ _ _ _ _ _ _ q21 q22 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                         have q24 := Cash.Proof.both _ _ _ _ _ _ _ q6 q12 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                         have q25 := @Cash.Proof.sendCmp ℝ q2 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 2 n p
                                         have q26 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                         have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 2) q26
                                         have q28 := @Cash.Proof.ajs ℝ q2 q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                         have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q27 q28
                                         have q30 := Cash.L.packD _ _ (Cash.Proof.certify _ _ _ _ q29 q25)
                                         have q31 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                         have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q2 q3) rfl
                                         have q33 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q3)
                                         have q34 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q31 q32 q33) (Cash.L.negD _ _ 5 q24 q30)
                                         have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                         have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q3) rfl
                                         have q37 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q4
                                         have q38 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q35 q36 q37) (Cash.L.negD _ _ _ q23 q34)
                                         have q39 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q40 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q4) 1 Cash.Proof.eps))
                                         have q41 := @Cash.L.topD ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q4) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                         have q43 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast n))) => have q16 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 (Cash.Proof.negLT _ _ _ q1) :); have q17 := (Cash.L.intersect _ 5 6
                                           (Cash.L.packD _ _ q10) (Cash.L.negD _ _ 5 q11 (Cash.L.packD _ _ q16)) :);
                                           (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q4) q5 q7 (Cash.Proof.left1 _ _ _ _ _ q39 q40) _ _ _ _ q17 q20 q38 q41 (@Eq.refl Bool true) :)
                                         exact Classical.byContradiction q43))]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := DFunLike.coe (har σ) (roll n f k)
   let q3 := |q2|
   let q4 : ℝ := Nat.cast n ^ k
   let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q7 : ℝ := Nat.cast n - 1
   let q8 := Cash.Proof.pre (log q7) 1 Cash.Proof.eps
   let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
   have q10 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q6) q10
   let q12 : ℝ := Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps
   let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
   have q14 := @Cash.Proof.ajs ℝ q6 q13 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast n)) q11 q14
   have q16 := Cash.L.linkGiven _ _ _ q15 (@Cash.Proof.normAtom ℝ q6 (log q7))
   have q17 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl)
   have q18 := @Cash.Proof.cLeaf ℝ q6 q12 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q19 := Cash.Proof.both _ _ _ _ _ _ _ q10 q18 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q20 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q21 := @Cash.Proof.cLeaf ℝ q6 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := Cash.Proof.both _ _ _ _ _ _ _ q20 q21 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q23 := @Cash.Proof.sendCmp ℝ q6 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 2 n p
   have q24 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 2) q24
   have q26 := @Cash.Proof.ajs ℝ q6 q13 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
   have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast n)) q25 q26
   have q28 := Cash.L.packD _ _ (Cash.Proof.certify _ _ _ _ q27 q23)
   have q29 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q12) rfl
   have q31 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q12)
   have q32 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q29 q30 q31) (Cash.L.negD _ _ 5 q22 q28)
   have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q12) rfl
   have q35 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q13
   have q36 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q33 q34 q35) (Cash.L.negD _ _ _ q19 q32)
   have q37 := @Cash.Proof.aLeaf ℝ q6 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q38 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q13
   have q39 := @Cash.Proof.cLeaf ℝ q6 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q40 := Cash.Proof.both _ _ _ _ _ _ _ q10 q39 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q42 := fun (q5 : Cash.L.D q9 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q16 (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) (Cash.Proof.left0 _ _ _ _ _ q37 q38) (@Cash.Proof.azr ℝ q6 q9) 7 1 _ _ (Cash.L.negD _ _ _ q40
     (@Cash.L.topD ℝ _ _)) q17 q36 q5 (@Eq.refl Bool true)
   have q43 := @Cash.L.unpackD ℝ q6 q9 Cash.Proof.Kind.ge (Cash.L.refute _ _ q42)
   let q45 := Cash.Proof.pre (log q4⁻¹) 1 Cash.Proof.eps
   let q46 := Cash.Proof.leaf ⟨1, 0, 0⟩ q45
   let q47 := Cash.Proof.pre (log q2) 1 Cash.Proof.eps
   let q48 := Cash.Proof.leaf ⟨1, 0, 0⟩ q47
   let q49 := 0 - q2 / q4
   let q50 := log q49
   let q51 := Cash.Proof.pre q50 1 Cash.Proof.eps
   let q52 := Cash.Proof.leaf ⟨0, 1, 0⟩ q51
   let q53 := Cash.Proof.node (Cash.Proof.node q46 q48) q52
   let q54 := q4⁻¹
   let q55 := Cash.Proof.pre q54 1 Cash.Proof.eps
   have q56 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q55)
   have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
   have q58 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.normAtom ℝ q6 q54) q57
   let q59 := Cash.Proof.pre q2 1 q55
   have q60 := @Cash.Proof.cLeaf ℝ q6 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q61 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 q2 q4) q58) q60
   have q62 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q61 (@Cash.Proof.azl ℝ _ _)
   have q63 := Cash.L.linkGiven _ _ _ q62 (@Cash.Proof.normAtom ℝ q6 q50)
   have q64 := @Cash.Proof.cLeaf ℝ q6 q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q65 := Cash.Proof.leaf ⟨1, 0, 0⟩ q51
   have q66 := @Cash.L.linkNeg ℝ _ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q59) (Cash.Proof.leaf ⟨1, 0, 0⟩ q59) q65 q63 q64
   have q67 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.normAtom ℝ _ _)
   have q68 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q4 q4 _ _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normAtom ℝ q6 q54)) (@Cash.Proof.normAtom ℝ q6 (log q4⁻¹))
   have q69 := @Cash.Proof.cLeaf ℝ q6 q45 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q70 := @Cash.Proof.cLeaf ℝ q6 q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q71 := Cash.Proof.leaf ⟨0, 1, 0⟩ q45
   let q72 := Cash.Proof.leaf ⟨0, 1, 0⟩ q47
   have q73 := @Cash.Proof.both ℝ _ q71 q72 q46 q48 Cash.Proof.z Cash.Proof.z Cash.Proof.z q69 q70 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q74 := Cash.Proof.left0 _ _ _ _ _ q73 (@Cash.Proof.azl ℝ q6 q65)
   have q75 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q67 q68 q66 q57 (@Cash.Proof.ajs ℝ q6 q48 q46) q74
   let q78 := Cash.Proof.pre q2 1 Cash.Proof.eps
   let q80 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q81 := @Cash.Proof.cLeaf ℝ q6 q80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q82 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q81
   have q83 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q80)
   have q84 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q82 q83
   let q87 := Cash.Proof.leaf ⟨1, 0, 0⟩ q80
   let q89 := Cash.Proof.pre q4 1 Cash.Proof.eps
   let q90 := Cash.Proof.pre (rexp w) 1 q89
   let q91 := Cash.Proof.leaf ⟨1, 0, 0⟩ q90
   have q92 := Cash.Proof.preL (rexp w) _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q89)
   have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q92 rfl
   have q94 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q95 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp w) 1 Cash.Proof.eps))
   have q96 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (rexp w)) q94 q95
   have q97 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q96 (And.left (Cash.L.Rules.exp w))
   have q99 := And.right (@Cash.Rules.powFacts ℝ q6 (Nat.cast n) k)
   have q105 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast n)) q21
   have q106 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
   have q107 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q105 q106
   have q110 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q111 := Cash.Proof.left0 _ _ _ _ _ q20 (@Cash.Proof.azl ℝ q6 q13)
   have q112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q113 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q112 q17
   have q114 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast n)) (@Cash.Proof.normAtom ℝ q6 (log (Nat.cast n)))
   have q115 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q116 := Cash.Proof.pre (log (Nat.cast n)) 1 Cash.Proof.eps
   have q117 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q116)
   have q118 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q119 := @Cash.Proof.cLeaf ℝ q6 q116 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q120 := Cash.Proof.both _ _ _ _ _ _ _ q118 q119 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q121 := @Cash.L.topD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q116))
   have q123 := fun (q109 : Cash.L.D q13 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q114 q110 q111 (Cash.Proof.left0 _ _ _ _ _ q115 q117) _ _ _ 7 q109 q113 q36 (Cash.L.negD _ _ _ q120 q121) (@Eq.refl Bool true)
   have q125 := fun (q104 : @LE.le ℝ _ (Nat.cast n) 0) => have q108 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q107 q104 :); have q124 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q108) (Cash.L.negD _ _ _ q21
     (Cash.L.refute _ _ q123)) :); (Cash.L.botD _ q124 :)
   have q126 := fun (q98 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q89) 6) => have q103 := (fun (q100 : OfNat.ofNat (nat_lit 0) < HPow.hPow (α := ℝ) (Nat.cast n) k) => have q101 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
     (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q100 :); have q102 := (Cash.L.intersect _ 1 _
     (Cash.L.packD _ _ q101) q98 :); (Cash.L.botD _ q102 :) :); (Or.elim (And.left q99) q103 q125 :)
   have q128 := fun (q88 : Cash.L.D q91 6) => Cash.L.Product.conflict _ _ _ q93 1 _ _ (Cash.L.packD _ _ q97) (Cash.L.refute _ _ q126) q88 rfl
   have q129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q90) rfl
   have q130 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q129 (Cash.L.refute _ _ q128)
   have q131 := Eq.trans (@Cash.Rules.div_rule ℝ q6 (rexp w * q4) 2) (@Cash.Proof.normMul ℝ _ _ _ q91 _ _ (@Cash.Proof.normMul ℝ _ _ q4 _ _ q91 (@Cash.Proof.normAtom ℝ q6 (rexp w)) (@Cash.Proof.normAtom ℝ _ q4) q93)
     (@Cash.Proof.invConst ℝ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) q29) q129)
   have q132 := @Cash.Proof.cLeaf ℝ q6 q90 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q133 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (Cash.Proof.normNeg _ _ _ q131 q132) (@Cash.Proof.aj ℝ _ q87 _)
   have q135 := @Cash.Proof.cLeaf ℝ q6 q90 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q136 := Cash.Proof.both _ _ _ _ _ _ _ q81 q135 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   let q137 := Cash.Proof.leaf ⟨1, 0, 1⟩ q90
   have q138 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normAtom ℝ _ _)
   have q139 := @Cash.Proof.cLeaf ℝ q6 q80 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q140 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q80) q137 q87 Cash.Proof.z q137 q139 (@Cash.Proof.azl ℝ q6 q137)
   let q141 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
   have q142 := @Cash.Proof.cLeaf ℝ q6 q141 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q143 := Cash.Proof.pre (Cash.L.Lg q137) 1 Cash.Proof.eps
   let q144 := Cash.Proof.leaf ⟨1, 0, 0⟩ q143
   have q145 := Cash.Proof.left1 _ _ _ _ _ q142 (@Cash.Proof.azr ℝ q6 q144)
   let q146 := Cash.Proof.leaf ⟨0, 1, 0⟩ q141
   let q147 := Cash.Proof.node q144 q146
   have q155 := @Cash.Proof.cLeaf ℝ q6 q78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q156 := @Cash.Proof.normNeg ℝ _ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q78) (Cash.Proof.leaf ⟨0, 1, 0⟩ q78) (@Cash.Proof.normAtom ℝ q6 q2) q155
   have q157 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q78)
   have q158 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q156 q157
   have q171 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 q4))
   have q177 := @Cash.Proof.cLeaf ℝ q6 q89 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q178 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q177
   have q179 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q89)
   have q180 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q178 q179
   have q183 := fun (q176 : q4 ≤ 0) => have q181 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q180 q176 :); have q182 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q181) (@Cash.L.negD ℝ _ _ _ 1 q177 (Cash.L.refute _ _ q126)) :);
     (Cash.L.botD _ q182 :)
   have q184 := fun (q170 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q55) 6) => have q175 := (fun (q172 : 0 < q54) => have q173 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q54 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q54)
     (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q172 :); have q174 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q173) q170 :); (Cash.L.botD _ q174 :) :);
     (Or.elim (And.left q171) q175 q183 :)
   have q187 := @Cash.Proof.cLeaf ℝ q6 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q188 := @Cash.Proof.cLeaf ℝ q6 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q189 := @Cash.Proof.both ℝ _ q46 q48 q71 q72 Cash.Proof.z Cash.Proof.z Cash.Proof.z q187 q188 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q190 := @Cash.Proof.cLeaf ℝ q6 q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q191 := @Cash.Proof.both ℝ _ (Cash.Proof.node q46 q48) q52 (Cash.Proof.node q71 q72) q65 Cash.Proof.z Cash.Proof.z Cash.Proof.z q189 q190 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q195 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q51) rfl
   have q196 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q45) (@Eq.refl Bool true)
   have q197 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q47) (@Eq.refl Bool true)
   have q198 := @Cash.Proof.mulL ℝ _ q46 q48 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q71 q72 (Cash.Proof.node q71 q72) q196 q197 (@Cash.Proof.aj ℝ q6 q71 q72)
   have q199 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q71 q72) q65
   have q204 := @Cash.Proof.cLeaf ℝ q6 q143 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q205 := Cash.Proof.both _ _ _ _ _ _ _ q204 q142 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   let q206 := Cash.Proof.leaf ⟨1, 0, 0⟩ q141
   let q209 := q7⁻¹
   let q210 := Cash.Proof.pre q209 1 Cash.Proof.eps
   let q211 := Cash.Proof.pre (rexp w) 1 q210
   let q212 := Cash.Proof.leaf ⟨1, 0, 1⟩ q211
   let q213 := Cash.Proof.pre (Cash.L.Lg q212) 1 Cash.Proof.eps
   let q214 := Cash.Proof.leaf ⟨1, 0, 0⟩ q213
   let q215 := Cash.Proof.leaf ⟨1, 0, 0⟩ q211
   let q216 := Cash.Proof.pre (Cash.L.Lg q215) 1 Cash.Proof.eps
   let q217 := Cash.Proof.leaf ⟨0, 1, 0⟩ q216
   let q218 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q214) q217
   have q219 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q211) rfl
   have q220 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q221 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) q110 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q220 q115
   let q222 := Cash.Proof.leaf ⟨1, 0, 0⟩ q216
   have q223 := @Cash.Proof.ajs ℝ q6 q222 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q224 := @Cash.Proof.cLeaf ℝ q6 q216 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q225 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ q214 _ _ q214 q118 (@Cash.Proof.azl ℝ _ q214)) q224 (@Cash.Proof.azr ℝ q6 q214)
   have q226 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q215) q221 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q212) q219 q223 q225
   have q228 := @Cash.Proof.preL ℝ _ (rexp w) Cash.Proof.eps q210 q210 1 (@Cash.Proof.epsL ℝ q6 q210)
   have q229 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q228 (@Eq.refl Bool true)
   have q231 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 q7))
   have q237 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q238 := Cash.Proof.both _ _ _ _ _ _ _ q237 q21 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   let q239 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
   have q240 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) (Cash.Proof.normNeg _ _ _ q15 q238) (@Cash.Proof.azl ℝ q6 q239)
   have q244 := fun (q242 : Cash.L.D q239 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q16 (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) (Cash.Proof.left0 _ _ _ _ _ q37 q38) (@Cash.Proof.azr ℝ q6 q9) 6 1 _ _
     (@Cash.L.negD ℝ _ q239 _ 5 q40 q242) q17 q36 (@Cash.L.topD ℝ q6 q9) rfl
   have q246 := fun (q236 : q7 ≤ 0) => have q241 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q240 q236 :); have q245 := (Cash.L.intersect _ 5 _ (Cash.L.packD _ _ q241) (Cash.L.refute _ _ q244) :); (Cash.L.botD _ q245 :)
   have q247 := fun (q230 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q210) 6) => have q235 := (fun (q232 : 0 < q209) => have q233 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q209 _ _ _ _
     (@Cash.Proof.normAtom ℝ _ q209) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q232 :); have q234 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q233) q230 :);
     (Cash.L.botD _ q234 :) :); (Or.elim (And.left q231) q235 q246 :)
   have q249 := fun (q227 : Cash.L.D q215 6) => Cash.L.Product.conflict _ _ _ q229 1 _ _ (Cash.L.packD _ _ q97) (Cash.L.refute _ _ q247) q227 (@Eq.refl Bool true)
   have q250 := @Cash.L.weaken ℝ _ q215 1 3 rfl (Cash.L.refute _ _ q249)
   have q251 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q219 q250
   have q252 := fun (q208 : Cash.L.D q218 3) => Cash.L.orClash _ _ _ _ q226 q251 q208
   have q253 := @Cash.L.unpackD ℝ q6 q218 Cash.Proof.Kind.eq (Cash.L.refute _ _ q252)
   have q254 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q216) rfl
   have q255 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q256 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q255 rfl
   have q257 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q213) (@Eq.refl Bool true)
   let q258 := Cash.Proof.leaf ⟨0, 1, 0⟩ q213
   have q259 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q258
   have q260 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q258) q222
   have q261 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q256 q257 q259) q254 q260
   let q263 := Cash.Proof.pre (Cash.L.Lg q91) 1 Cash.Proof.eps
   let q264 := Cash.Proof.leaf ⟨0, 1, 0⟩ q263
   let q265 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q264) q144
   have q266 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q91) q221 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q137) q129 (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.left0 ℝ _ _ q144 _ _ q144
     (@Cash.Proof.both ℝ _ _ q264 _ _ _ _ _ q118 (@Cash.Proof.cLeaf ℝ _ q263 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ q144))
   have q267 := @Cash.L.weaken ℝ _ q91 1 3 rfl (Cash.L.refute _ _ q128)
   have q268 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q129 q267
   have q269 := fun (q262 : Cash.L.D q265 3) => Cash.L.orClash _ _ _ _ q266 q268 q262
   have q270 := @Cash.L.unpackD ℝ q6 q265 Cash.Proof.Kind.eq (Cash.L.refute _ _ q269)
   have q271 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q253 q261) q270 (@Cash.Proof.both ℝ _ _ q222 _ q144 _ _ _ (@Cash.Proof.both ℝ _ _ q258 _ q264 _ _ _ q115 (@Cash.Proof.aj ℝ _ q258 q264) (@Cash.Proof.azl ℝ _ _))
     (@Cash.Proof.ajs ℝ _ q222 q144) (@Cash.Proof.aj ℝ _ _ _))
   have q272 := @Cash.Proof.cLeaf ℝ q6 q143 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q273 := @Cash.Proof.right0 ℝ _ q144 q222 (Cash.Proof.leaf ⟨0, 1, 0⟩ q143) Cash.Proof.z q222 q272 (@Cash.Proof.azl ℝ q6 q222)
   have q274 := Cash.Proof.left0 _ _ _ _ _ q273 (@Cash.Proof.aj ℝ q6 q222 q206)
   have q275 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q258 q264) (Cash.Proof.node q222 q206)
   let q278 := |q49|
   let q279 := Cash.Proof.pre (log q278) 1 Cash.Proof.eps
   let q280 := Cash.Proof.leaf ⟨0, 1, 0⟩ q279
   let q281 := Cash.Proof.node q214 q280
   have q282 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q219 (@Cash.L.topD ℝ q6 q215)
   let q284 := Cash.Proof.pre q278 1 Cash.Proof.eps
   have q295 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q296 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q6 2) q29
   have q297 := Cash.Proof.normMul _ _ _ _ _ (@Eq.trans ℝ _ _ q215 (@Cash.Rules.div_rule ℝ _ _ q7) (@Cash.Proof.normMul ℝ _ _ q209 _ _ q215 (@Cash.Proof.normAtom ℝ q6 (rexp w)) (@Cash.Proof.normAtom ℝ _ q209) q229)) q296 q219
   have q298 := Eq.trans (@Cash.Rules.div_rule ℝ q6 (rexp w / q7) 2) q297
   have q299 := @Cash.Proof.cLeaf ℝ q6 q284 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q300 := @Cash.Proof.normNeg ℝ _ q278 (Cash.Proof.leaf ⟨1, 0, 0⟩ q284) (Cash.Proof.leaf ⟨0, 1, 0⟩ q284) (@Cash.Proof.normAtom ℝ q6 q278) q299
   have q301 := @Cash.Proof.aj ℝ q6 q212 (Cash.Proof.leaf ⟨0, 1, 0⟩ q284)
   have q302 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q298 q300 q301) i
   have q303 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q211) rfl
   have q304 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q6 q284) (@Eq.refl Bool true)
   have q305 := @Cash.Proof.aj ℝ q6 q215 (Cash.Proof.leaf ⟨0, 2, 0⟩ q284)
   have q306 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q303 q304 q305) (Cash.L.packD _ _ q302)
   have q307 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q284) rfl
   have q308 := @Cash.Proof.mulL ℝ _ q215 (Cash.Proof.leaf ⟨0, 2, 0⟩ q284) (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q212 (Cash.Proof.leaf ⟨0, 1, 0⟩ q284) (Cash.Proof.node q212 (Cash.Proof.leaf ⟨0, 1, 0⟩ q284)) q219 q307 q301
   have q309 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q308 q306
   have q310 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q278) (@Cash.Proof.normAtom ℝ _ _)
   have q311 := @Cash.Proof.cLeaf ℝ q6 q284 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q312 := @Cash.Proof.left1 ℝ _ q212 (Cash.Proof.leaf ⟨0, 1, 0⟩ q284) (Cash.Proof.leaf ⟨1, 0, 0⟩ q284) Cash.Proof.z q212 q311 (@Cash.Proof.azr ℝ q6 q212)
   have q313 := @Cash.Proof.cLeaf ℝ q6 q279 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q314 := Cash.Proof.left1 _ _ _ _ _ q313 (@Cash.Proof.azr ℝ q6 q214)
   have q318 := @Cash.Proof.cLeaf ℝ q6 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q319 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
   have q320 := @Cash.Proof.normNeg ℝ _ (log q7) q9 q319 (@Cash.Proof.normAtom ℝ q6 (log q7)) q318
   let q321 := Cash.Proof.pre (log q7⁻¹) 1 Cash.Proof.eps
   have q322 := @Cash.Proof.cLeaf ℝ q6 q321 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q323 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q7⁻¹)) q322
   let q324 := Cash.Proof.leaf ⟨0, 1, 0⟩ q321
   have q325 := Cash.Proof.normSub _ _ _ _ _ q320 q323 (@Cash.Proof.aj ℝ q6 q319 q324)
   have q326 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q325 (And.right (And.right (Cash.L.Rules.inv q7)))
   have q327 := @Cash.Proof.cLeaf ℝ q6 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q328 := @Cash.Proof.cLeaf ℝ q6 q321 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q329 := Cash.Proof.leaf ⟨1, 0, 0⟩ q321
   have q330 := @Cash.Proof.both ℝ _ q319 q324 q9 q329 Cash.Proof.z Cash.Proof.z Cash.Proof.z q327 q328 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q331 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q9 q329) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q330 (Cash.L.packD _ _ q326))
   have q332 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q8) (@Eq.refl Bool true)
   have q333 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q321) rfl
   have q334 := @Cash.Proof.mulL ℝ _ q9 q329 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q319 q324 (Cash.Proof.node q319 q324) q332 q333 (@Cash.Proof.aj ℝ q6 q319 q324)
   have q335 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q4⁻¹)) q187
   let q336 := Cash.Proof.pre (log q4) 1 Cash.Proof.eps
   have q337 := @Cash.Proof.cLeaf ℝ q6 q336 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q338 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q4)) q337
   let q339 := Cash.Proof.leaf ⟨0, 1, 0⟩ q336
   have q340 := Cash.Proof.normSub _ _ _ _ _ q338 q335 (@Cash.Proof.ajs ℝ q6 q339 q71)
   have q341 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q340 (And.right (And.right (Cash.L.Rules.inv q4)))
   have q342 := @Cash.Proof.cLeaf ℝ q6 q336 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q343 := Cash.Proof.both _ _ _ _ _ _ _ q69 q342 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   let q344 := Cash.Proof.leaf ⟨1, 0, 0⟩ q336
   have q345 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q46 q344) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q343 (Cash.L.packD _ _ q341))
   have q346 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q331 q334) q345 (@Cash.Proof.left0 ℝ _ q319 q324 _ _ _ (@Cash.Proof.right1 ℝ _ q46 q344 q319 _ _ (@Cash.Proof.ajs ℝ _ q319 q344) (@Cash.Proof.aj ℝ _ q46 _))
     (@Cash.Proof.aj ℝ _ _ q324))
   let q347 := Cash.Proof.node q344 q214
   let q348 := Cash.Proof.node q280 q319
   have q349 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q214 q344) (@Cash.Proof.aj ℝ q6 q280 q319) (@Cash.Proof.aj ℝ q6 q347 q348)
   let q350 := Cash.Proof.node q347 q348
   have q351 := Cash.Proof.right1 _ _ _ _ _ q349 (@Cash.Proof.aj ℝ q6 q46 q350)
   have q352 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q46 q350) q324
   have q354 := @Cash.Proof.cLeaf ℝ q6 q213 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q355 := @Cash.Proof.left0 ℝ _ q258 q264 q214 Cash.Proof.z q264 q354 (@Cash.Proof.azl ℝ q6 q264)
   let q356 := Cash.Proof.node q344 q264
   have q357 := @Cash.Proof.right1 ℝ _ q344 q214 (Cash.Proof.node q258 q264) q264 q356 q355 (@Cash.Proof.aj ℝ q6 q344 q264)
   have q358 := Cash.Proof.right0 _ _ _ _ _ q357 (@Cash.Proof.aj ℝ q6 q356 q348)
   have q359 := Cash.Proof.right1 _ _ _ _ _ q358 (@Cash.Proof.aj ℝ _ q46 _)
   let q360 := Cash.Proof.node q324 q206
   have q361 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q206 q324) (@Cash.Proof.aj ℝ q6 q222 q360)
   have q362 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q46 (Cash.Proof.node q356 q348)) (Cash.Proof.node q222 q360)
   let q364 := Cash.Proof.node q319 q72
   have q365 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q72 q319) (@Cash.Proof.aj ℝ q6 q280 q364)
   let q366 := Cash.Proof.node q280 q364
   have q367 := Cash.Proof.right1 _ _ _ _ _ q365 (@Cash.Proof.aj ℝ q6 q356 q366)
   let q368 := Cash.Proof.node q356 q366
   have q369 := Cash.Proof.both _ _ _ _ _ _ _ q69 q367 (@Cash.Proof.azl ℝ q6 q368)
   let q370 := Cash.Proof.node q65 q324
   have q371 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q65 q324) (@Cash.Proof.aj ℝ q6 q370 q206)
   let q372 := Cash.Proof.node q370 q206
   have q373 := Cash.Proof.right1 _ _ _ _ _ q371 (@Cash.Proof.aj ℝ q6 q222 q372)
   have q374 := @Cash.Proof.aj ℝ q6 q368 (Cash.Proof.node q222 q372)
   have q376 := @Cash.Proof.cLeaf ℝ q6 q279 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q377 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q376
   have q378 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q50) q377 (@Cash.Proof.ajs ℝ q6 q65 q280)
   have q379 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q378 (And.right (And.right (Cash.L.Rules.abs q49)))
   have q380 := @Cash.Proof.cLeaf ℝ q6 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q381 := Cash.Proof.both _ _ _ _ _ _ _ q313 q380 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   let q382 := Cash.Proof.leaf ⟨1, 0, 0⟩ q279
   have q383 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q382 q52) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q381 (Cash.L.packD _ _ q379))
   let q385 := Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps
   let q386 := Cash.Proof.node q222 (Cash.Proof.node q324 (Cash.Proof.leaf ⟨0, 1, 0⟩ q385))
   have q387 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 (rexp w)) (@Cash.Proof.normAtom ℝ q6 (log (rexp w)))
   have q388 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q7 q7 _ _ q15 q15 (@Cash.Proof.normAtom ℝ _ q209)) (@Cash.Proof.normAtom ℝ q6 (log q7⁻¹))
   let q389 := Cash.Proof.leaf ⟨1, 0, 0⟩ q385
   have q390 := @Cash.Proof.cLeaf ℝ q6 q385 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q391 := Cash.Proof.both _ _ _ _ _ _ _ q328 q390 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q392 := Cash.Proof.left1 _ _ _ _ _ q391 (@Cash.Proof.azr ℝ q6 q222)
   have q393 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q387 q388 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q215) q229 (@Cash.Proof.ajs ℝ q6 q389 q329) q392
   have q394 := fun (q384 : Cash.L.D q386 3) => Cash.L.orClash _ _ _ _ q393 q250 q384
   have q395 := @Cash.L.unpackD ℝ q6 q386 Cash.Proof.Kind.eq (Cash.L.refute _ _ q394)
   have q396 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q216) rfl
   have q397 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q321) rfl
   have q398 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q385) rfl
   have q399 := Cash.Proof.mulL _ _ _ _ _ _ q397 q398 (@Cash.Proof.aj ℝ q6 q329 q389)
   have q400 := @Cash.Proof.aj ℝ q6 q217 (Cash.Proof.node q329 q389)
   have q401 := Cash.Proof.heqMul _ _ _ q395 (Cash.Proof.mulL _ _ _ _ _ _ q396 q399 q400)
   let q402 := Cash.Proof.node q52 q329
   have q403 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q52 q329) (@Cash.Proof.aj ℝ q6 q402 q389)
   let q404 := Cash.Proof.node q402 q389
   have q405 := Cash.Proof.right1 _ _ _ _ _ q403 (@Cash.Proof.aj ℝ q6 q217 q404)
   have q406 := @Cash.Proof.aj ℝ q6 q382 (Cash.Proof.node q217 q404)
   have q407 := Cash.Proof.hadd _ _ _ _ _ q383 q401 (Cash.Proof.left1 _ _ _ _ _ q405 q406)
   let q409 := Cash.Proof.node q356 q389
   have q410 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q387 (@Cash.L.linkGiven ℝ _ _ q4 _ q344 (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normAtom ℝ q6 (log q4))) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q91) q93
     (@Cash.Proof.ajs ℝ q6 q389 q344) (@Cash.Proof.both ℝ _ _ _ q344 q389 _ _ _ (@Cash.Proof.left0 ℝ _ q339 _ q344 _ _ q342 (@Cash.Proof.azl ℝ _ _)) q390 (@Cash.Proof.azr ℝ _ _))
   have q411 := @Cash.Proof.cLeaf ℝ q6 q385 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q412 := @Cash.Proof.cLeaf ℝ q6 q263 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q413 := Cash.Proof.leaf ⟨1, 0, 0⟩ q263
   have q414 := @Cash.Proof.both ℝ _ q344 q264 q339 q413 Cash.Proof.z Cash.Proof.z Cash.Proof.z q337 q412 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q415 := Cash.Proof.both _ _ _ _ _ _ _ q414 q411 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q417 := fun (q408 : Cash.L.D q409 3) => Cash.L.orClash _ _ _ _ q410 q267 (Cash.L.negD _ _ _ q415 q408)
   have q418 := @Cash.L.unpackD ℝ q6 q409 Cash.Proof.Kind.eq (Cash.L.refute _ _ q417)
   have q419 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q385) rfl
   have q420 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q336) rfl
   have q421 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q263) (@Eq.refl Bool true)
   let q422 := Cash.Proof.node q339 q413
   have q423 := @Cash.Proof.mulL ℝ _ q344 q264 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q339 q413 q422 q420 q421 (@Cash.Proof.aj ℝ q6 q339 q413)
   have q424 := @Cash.Proof.aj ℝ q6 q422 (Cash.Proof.leaf ⟨0, 1, 0⟩ q385)
   have q425 := Cash.Proof.heqMul _ _ _ q418 (Cash.Proof.mulL _ _ _ _ _ _ q423 q419 q424)
   have q426 := @Cash.Proof.left1 ℝ _ q402 q389 (Cash.Proof.leaf ⟨0, 1, 0⟩ q385) Cash.Proof.z q402 q411 (@Cash.Proof.azr ℝ q6 q402)
   have q427 := Cash.Proof.left1 _ _ _ _ _ q426 (@Cash.Proof.aj ℝ q6 q217 q402)
   have q428 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q422 q382) (Cash.Proof.node q217 q402)
   have q429 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q382 q422) q427 q428
   have q430 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q407 q425 q429
   have q431 := @Cash.Proof.cLeaf ℝ q6 q141 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q432 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q431
   have q433 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q2)) q432 (@Cash.Proof.aj ℝ q6 q48 q146)
   have q434 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q433 (And.right (And.right (Cash.L.Rules.abs q2)))
   have q435 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q430 (Cash.L.unpackD _ _ (Cash.L.packD _ _ q434)) (@Cash.Proof.both ℝ _ _ _ q48 q146 _ _ _ (@Cash.Proof.left1 ℝ _ q422 q382 q48 _ _ (@Cash.Proof.aj ℝ _ q382 q48)
     (@Cash.Proof.aj ℝ _ q422 _)) (@Cash.Proof.left1 ℝ _ q217 q402 q146 _ _ (@Cash.Proof.aj ℝ _ q402 q146) (@Cash.Proof.aj ℝ _ q217 _)) (@Cash.Proof.aj ℝ _ _ _))
   have q436 := @Cash.Proof.left1 ℝ _ q319 q72 q48 Cash.Proof.z q319 q70 (@Cash.Proof.azr ℝ q6 q319)
   have q437 := @Cash.Proof.both ℝ _ q280 q364 q382 q48 Cash.Proof.z q319 q319 q313 q436 (@Cash.Proof.azl ℝ q6 q319)
   have q438 := @Cash.Proof.both ℝ _ q356 q366 q422 (Cash.Proof.node q382 q48) Cash.Proof.z q319 q319 q414 q437 (@Cash.Proof.azl ℝ q6 q319)
   have q439 := @Cash.Proof.cLeaf ℝ q6 q216 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q440 := Cash.Proof.both _ _ _ _ _ _ _ q380 q328 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q441 := Cash.Proof.both _ _ _ _ _ _ _ q440 q431 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q442 := Cash.Proof.both _ _ _ _ _ _ _ q439 q441 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q443 := Cash.Proof.both _ _ _ _ _ _ _ q438 q442 (@Cash.Proof.azr ℝ q6 q319)
   have q446 := fun (q1 : ¬q3 ≤ rexp w * q4 / 2) => have q134 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q133 (@Cash.Proof.negLE ℝ _ q3 _ q1) :); have q149 := (fun (q86 : Cash.L.D q87 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
     (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q137) q138 q140 q145 _ _ 2 _ q130 q86 (Cash.L.negD _ _ 1 q136 (Cash.L.packD _ _ q134)) (@Cash.L.topD ℝ q6 q147) (@Eq.refl Bool true) :); have q150 := (@Cash.L.weaken ℝ _ q87 1 3 rfl
     (Cash.L.refute _ _ q149) :); have q152 := (fun (q79 : q3 = 0) => have q85 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q84 q79 :); have q151 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q85) (Cash.L.negD _ _ _ q81 q150) :);
     (Cash.L.botD _ q151 :) :); have q169 := (fun (q77 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q78) 4) => have q161 := (fun (q154 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 0) => have q159 := (Cash.L.packD _ _
     (Cash.Proof.certify _ _ _ _ q158 q154) :); have q160 := (Cash.L.intersect _ 1 6 q159 (@Cash.L.negD ℝ _ _ _ 5 q155 (@Cash.L.weaken ℝ _ _ 4 5 (@Eq.refl Bool true) q77)) :); (Cash.L.botD _ q160 :) :); have q165 := (fun
     (q162 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 q2) => have q163 := (Cash.L.packD _ _ (@Cash.Proof.certify ℝ _ _ _ q2 _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q94 (@Cash.Proof.azr ℝ _ _)) q162) :);
     have q164 := (Cash.L.intersect _ 1 _ q163 (@Cash.L.weaken ℝ _ _ 4 6 (@Eq.refl Bool true) q77) :); (Cash.L.botD _ q164 :) :); have q167 := (fun (q153 : q2 ≠ 0) => @Or.elim (Cash.Proof.cmp Cash.Proof.Kind.gt q2 0)
     (Cash.Proof.cmp Cash.Proof.Kind.gt 0 q2) _ (Cash.Proof.neCases _ _ _ q153) q161 q165 :); (Or.elim (And.left (Cash.L.Rules.abs q2)) q152 q167 :) :); have q186 := (fun (q76 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q59) 4) =>
     Cash.L.Product.conflict _ _ _ q57 _ _ _ (Cash.L.refute _ _ q169) (Cash.L.refute _ _ q184) q76 rfl :); have q193 := (fun (q44 : Cash.L.D q53 3) => Cash.L.orClash _ _ _ _ q75 (Cash.L.refute _ _ q186) (Cash.L.negD _ _ _ q191 q44) :);
     have q194 := (@Cash.L.unpackD ℝ q6 q53 Cash.Proof.Kind.eq (Cash.L.refute _ _ q193) :); have q200 := (Cash.Proof.heqMul _ _ _ q194 (Cash.Proof.mulL _ _ _ _ _ _ q198 q195 q199) :); have q203 := (fun (q201 : Cash.L.D q147 5) =>
     Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q137) q138 q140 q145 _ _ 2 _ q130 (@Cash.L.topD ℝ q6 q87) (Cash.L.negD _ _ 1 q136 (Cash.L.packD _ _ q134)) q201 rfl :); have q207 := (@Cash.L.unpackD ℝ q6
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q143) q206) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q205 (Cash.L.refute _ _ q203)) :); have q276 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q207 q271
     (Cash.Proof.right1 _ _ _ _ _ q274 q275) :); have q288 := (fun (q285 : q49 = 0) => have q286 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ q49 _ _ _ (@Cash.Proof.normZero ℝ q6)
     (@Cash.Proof.normNeg ℝ _ q49 _ _ q62 q64) (@Cash.Proof.azl ℝ _ _)) q285 :); have q287 := (Cash.L.intersect _ 4 _ (Cash.L.packD _ _ q286) (Cash.L.refute _ _ q186) :); (Cash.L.botD _ q287 :) :); have q294 := (fun (q283 : Cash.L.D
     (Cash.Proof.leaf ⟨1, 0, 0⟩ q284) 6) => have q292 := (fun (q289 : 0 < q278) => have q290 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q278 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q278) q94
     (@Cash.Proof.azr ℝ _ _)) q289 :); have q291 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q290) q283 :); (Cash.L.botD _ q291 :) :); (Or.elim (And.left (And.right (Cash.L.Rules.abs q49))) q288 q292 :) :); have q316 := (fun
     (q277 : Cash.L.D q281 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q212) q310 q312 q314 _ _ _ _ q282 (Cash.L.refute _ _ q294) q309 q277 (@Eq.refl Bool true) :);
     have q317 := (@Cash.L.unpackD ℝ q6 q281 Cash.Proof.Kind.ge (Cash.L.refute _ _ q316) :); have q353 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q317 q346 (Cash.Proof.right0 _ _ _ _ _ q351 q352) :);
     have q363 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q276 q353 (Cash.Proof.both _ _ _ _ _ _ _ q359 q361 q362) :); have q375 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q200 q363
     (Cash.Proof.both _ _ _ _ _ _ _ q369 q373 q374) :); have q444 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q375 q435 q443 :); have q445 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q43 q444 q318 :);
     (Cash.Proof.hfalse q445 :)
   exact Classical.byContradiction q446)

theorem smaller {v : ℝ} (e : exp w / (n-1) + 2 * HR.rad K ≤ exp v) (i : Fin k) :
    Encoder.Cube v (digit n f i) := by
  intro σ
  rw [digit,map_sub]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := DFunLike.coe (har σ) (roll n f i.val)
   let q3 := DFunLike.coe (har σ) (HR.approx (mirror n k i.val (roll n f k)))
   let q4 := q2 - q3
   let q5 := |q4|
   let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q8 := |q4|
   let q9 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q10 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) q10
   let q12 := Cash.Proof.pre q2 1 Cash.Proof.eps
   let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
   let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
   have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) q11 (@Cash.Proof.ajs ℝ q7 q13 q14)
   let q16 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q17 := @Cash.Proof.cLeaf ℝ q7 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q17
   let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
   let q20 := Cash.Proof.node q14 q19
   have q21 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q14 q19) (@Cash.Proof.aj ℝ q7 q20 q13)
   have q23 := fun (q6 : q8 = q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q15 q18 q21) q6
   have q25 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q26 := @Cash.Proof.cLeaf ℝ q7 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q27 := Cash.Proof.both _ _ _ _ _ _ _ q25 q26 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
   let q29 := Cash.Proof.node q28 q19
   let q30 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
   have q31 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q28 q19) (@Cash.Proof.aj ℝ q7 q29 q30)
   have q32 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q15 q27) q18 q31
   have q34 := fun (q24 : q8 = -q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q32 q24
   have q35 := And.right (And.right (@Cash.Rules.abs_rule ℝ q7 q4))
   have q37 := @HR.approx_close _ _ qi2 (mirror n k i.val (roll n f k)) σ
   let q38 := mirror n k i.val (roll n f k) σ
   let q39 := q3 - q38
   let q40 := |q39|
   let q41 := Cash.Proof.pre q40 1 Cash.Proof.eps
   have q42 := @Cash.Proof.cLeaf ℝ q7 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q40) q42
   let q44 := Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps
   have q45 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q44) (Cash.Proof.leaf ⟨0, 1, 0⟩ q41)
   have q46 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (HR.rad K)) q43 q45
   have q47 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q46 q37
   have q48 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q49 := @Cash.Rules.div_rule ℝ q7 (rexp w / (Nat.cast n - 1)) 2
   have q50 := @Cash.Rules.div_rule ℝ q7 (rexp w) (Nat.cast n - 1)
   let q51 : ℝ := (Nat.cast n - 1)⁻¹
   have q52 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre q51 1 Cash.Proof.eps)
   have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (rexp w) _ _ _ 1 q52) (@Eq.refl Bool true)
   have q54 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (rexp w)) (@Cash.Proof.normAtom ℝ q7 q51) q53
   have q55 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q56 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q7 2) q55
   let q57 := Cash.Proof.pre (rexp w) 1 (Cash.Proof.pre q51 1 Cash.Proof.eps)
   have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q57) (@Eq.refl Bool true)
   have q59 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans q50 q54) q56 q58
   let q60 := q2 - q38
   let q61 := |q60|
   let q62 := Cash.Proof.pre q61 1 Cash.Proof.eps
   have q63 := @Cash.Proof.cLeaf ℝ q7 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q64 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q61) q63
   have q65 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 1⟩ q57) (Cash.Proof.leaf ⟨0, 1, 0⟩ q62)
   have q66 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans q49 q59) q64 q65
   have q67 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q66 (close p h (LT.lt.le (@Fin.isLt k i)) σ)
   have q68 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q7 2) q55
   let q69 := Cash.Proof.pre (rexp v) 1 Cash.Proof.eps
   have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q69) rfl
   have q71 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (rexp v)) q68 q70
   have q72 := Eq.trans (@Cash.Rules.div_rule ℝ q7 (rexp v) 2) q71
   have q73 := @Cash.Proof.cLeaf ℝ q7 q69 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q74 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) (Cash.Proof.normNeg _ _ _ q72 q73) (@Cash.Proof.aj ℝ _ _ _)
   have q78 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q44) rfl
   have q79 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 2) (@Cash.Proof.normAtom ℝ q7 (HR.rad K)) q78
   have q80 := Cash.Proof.normAdd _ _ _ _ _ (Eq.trans q50 q54) q79 (@Cash.Proof.aj ℝ _ _ _)
   have q81 := @Cash.Proof.cLeaf ℝ q7 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q82 := @Cash.Proof.cLeaf ℝ q7 q44 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q83 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q57) (Cash.Proof.leaf ⟨2, 0, 0⟩ q44) (Cash.Proof.leaf ⟨0, 1, 0⟩ q57) (Cash.Proof.leaf ⟨0, 2, 0⟩ q44) Cash.Proof.z Cash.Proof.z Cash.Proof.z q81 q82
     (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q84 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (rexp v)) (Cash.Proof.normNeg _ _ _ q80 q83) (@Cash.Proof.ajs ℝ _ _ _)
   have q85 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q84 e
   have q86 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q57) rfl
   have q87 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q44) rfl
   let q88 := Cash.Proof.leaf ⟨0, 1, 1⟩ q57
   let q89 := Cash.Proof.leaf ⟨0, 1, 0⟩ q44
   have q90 := Cash.Proof.mulL _ _ _ _ _ _ q86 q87 (@Cash.Proof.aj ℝ q7 q88 q89)
   let q91 := Cash.Proof.leaf ⟨1, 0, 1⟩ q69
   have q92 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q88 q89) q91
   have q93 := Cash.Proof.hmul _ _ _ _ _ q85 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q90 q70 q92)
   let q94 := Cash.Proof.pre q38 1 Cash.Proof.eps
   have q95 := @Cash.Proof.cLeaf ℝ q7 q94 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q96 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q38) q95
   let q97 := Cash.Proof.leaf ⟨0, 1, 0⟩ q94
   have q98 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) q96 (@Cash.Proof.aj ℝ q7 q28 q97)
   have q99 := @Cash.Proof.cLeaf ℝ q7 q94 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q100 := Cash.Proof.leaf ⟨1, 0, 0⟩ q94
   have q101 := @Cash.Proof.both ℝ _ q28 q97 q14 q100 Cash.Proof.z Cash.Proof.z Cash.Proof.z q10 q99 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q102 := Cash.Proof.both _ _ _ _ _ _ _ q25 q95 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q103 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q98 q101) q102
   have q104 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q40) q103 (@Cash.Proof.right1 ℝ _ q28 q97 _ _ _ (@Cash.Proof.ajs ℝ _ _ q97) (@Cash.Proof.aj ℝ _ q28 _))
   have q105 := @And.right (0 ≤ |q39|) (q39 ≤ |q39| ∧ -q39 ≤ |q39| ∧ (|q39| = q39 ∨ |q39| = -q39)) (@Cash.Rules.abs_rule ℝ q7 q39)
   have q106 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q104 (And.left (And.right q105))
   let q107 := Cash.Proof.node q97 q88
   have q108 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q88 q97) (@Cash.Proof.aj ℝ q7 q107 q89)
   let q109 := Cash.Proof.leaf ⟨1, 0, 0⟩ q41
   let q110 := Cash.Proof.node q107 q89
   let q111 := Cash.Proof.node q109 q91
   have q112 := Cash.Proof.both _ _ _ _ _ _ _ q108 (@Cash.Proof.ajs ℝ q7 q91 q109) (@Cash.Proof.aj ℝ q7 q110 q111)
   have q113 := @Cash.Proof.aj ℝ q7 q28 (Cash.Proof.node q110 q111)
   have q114 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q93 q106 (Cash.Proof.right1 _ _ _ _ _ q112 q113)
   have q115 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q61) (@Cash.Proof.normNeg ℝ _ q60 _ _ (@Cash.Proof.normSub ℝ _ q2 q38 q13 q97 _ (@Cash.Proof.normAtom ℝ q7 q2) q96 (@Cash.Proof.ajs ℝ _ q13 q97))
     (@Cash.Proof.both ℝ _ q97 q13 q100 q30 _ _ _ q99 q26 (@Cash.Proof.azl ℝ q7 Cash.Proof.z))) (@Cash.Proof.aj ℝ _ _ _)
   have q116 := @And.right (0 ≤ |q60|) (q60 ≤ |q60| ∧ -q60 ≤ |q60| ∧ (|q60| = q60 ∨ |q60| = -q60)) (@Cash.Rules.abs_rule ℝ q7 q60)
   have q117 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q115 (And.left q116)
   have q118 := @Cash.Proof.left0 ℝ _ q97 q88 q100 Cash.Proof.z q88 q99 (@Cash.Proof.azl ℝ q7 q88)
   let q119 := Cash.Proof.node q89 q30
   have q120 := Cash.Proof.both _ _ _ _ _ _ _ q118 (@Cash.Proof.aj ℝ q7 q89 q30) (@Cash.Proof.aj ℝ q7 q88 q119)
   let q121 := Cash.Proof.node q88 q119
   have q122 := Cash.Proof.left0 _ _ _ _ _ q120 (@Cash.Proof.aj ℝ q7 q121 q111)
   let q123 := Cash.Proof.leaf ⟨1, 0, 0⟩ q62
   have q124 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q123 q28) (Cash.Proof.node q121 q111)
   have q125 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q28 q123) q122 q124
   have q126 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q114 q117 q125
   have q127 := @Cash.Proof.cLeaf ℝ q7 q69 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q128 := @Cash.Proof.right1 ℝ _ q109 q91 (Cash.Proof.leaf ⟨0, 1, 1⟩ q69) Cash.Proof.z q109 q127 (@Cash.Proof.azr ℝ q7 q109)
   have q129 := @Cash.Proof.cLeaf ℝ q7 q57 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q130 := Cash.Proof.right1 _ _ _ _ _ q26 (@Cash.Proof.azr ℝ q7 q89)
   have q131 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 1⟩ q57) q13 q88 q119 Cash.Proof.z q89 q89 q129 q130 (@Cash.Proof.azl ℝ q7 q89)
   have q132 := Cash.Proof.both _ _ _ _ _ _ _ q131 q128 (@Cash.Proof.aj ℝ q7 q89 q109)
   have q133 := @Cash.Proof.cLeaf ℝ q7 q62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q134 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q62) q14 q123 q28 Cash.Proof.z Cash.Proof.z Cash.Proof.z q133 q25 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q135 := Cash.Proof.both _ _ _ _ _ _ _ q134 q132 (@Cash.Proof.azl ℝ q7 (Cash.Proof.node q89 q109))
   have q142 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q40 q39 q109 _ _ (@Cash.Proof.normAtom ℝ q7 q40) (Cash.Proof.normNeg _ _ _ q98 q101) (@Cash.Proof.right1 ℝ _ q14 q100 q109 _ _
     (@Cash.Proof.ajs ℝ _ q109 q100) (@Cash.Proof.aj ℝ _ q14 _))) (And.left q105)
   let q143 := Cash.Proof.node q100 q88
   have q144 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q88 q100) (@Cash.Proof.aj ℝ q7 q143 q89)
   let q145 := Cash.Proof.node q143 q89
   have q146 := Cash.Proof.both _ _ _ _ _ _ _ q144 (@Cash.Proof.ajs ℝ q7 q91 q109) (@Cash.Proof.aj ℝ q7 q145 q111)
   have q147 := @Cash.Proof.aj ℝ q7 q14 (Cash.Proof.node q145 q111)
   have q148 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q93 q142 (Cash.Proof.right1 _ _ _ _ _ q146 q147)
   have q149 := @Cash.Proof.cLeaf ℝ q7 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q150 := Cash.Proof.both _ _ _ _ _ _ _ q95 q149 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q151 := Cash.Proof.both _ _ _ _ _ _ _ q99 q26 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q152 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ q2 q38 q13 q97 _ (@Cash.Proof.normAtom ℝ q7 q2) q96 (@Cash.Proof.ajs ℝ _ q13 q97)) q151
   have q153 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q61) (Cash.Proof.normNeg _ _ _ q152 q150) (@Cash.Proof.aj ℝ _ q123 _)
   have q154 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q153 (And.left (And.right q116))
   have q155 := Cash.Proof.left0 _ _ _ _ _ q95 (@Cash.Proof.azl ℝ q7 q88)
   let q156 := Cash.Proof.node q89 q13
   have q157 := Cash.Proof.both _ _ _ _ _ _ _ q155 (@Cash.Proof.aj ℝ q7 q89 q13) (@Cash.Proof.aj ℝ q7 q88 q156)
   let q158 := Cash.Proof.node q88 q156
   have q159 := Cash.Proof.left0 _ _ _ _ _ q157 (@Cash.Proof.aj ℝ q7 q158 q111)
   have q160 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q123 q14) (Cash.Proof.node q158 q111)
   have q161 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q14 q123) q159 q160
   have q162 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q148 q154 q161
   have q163 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ q28 q123 q14 _ _ _ q133 q10 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.both ℝ _ _ _ q158 q111 q89 q109 _ (@Cash.Proof.both ℝ _ _ q30 q88 q156 _ q89 q89 q129
     (@Cash.Proof.right1 ℝ _ q89 q13 q30 _ q89 q149 (@Cash.Proof.azr ℝ q7 q89)) (@Cash.Proof.azl ℝ q7 q89)) q128 (@Cash.Proof.aj ℝ q7 q89 q109)) (@Cash.Proof.azl ℝ q7 (Cash.Proof.node q89 q109))
   have q168 := fun (q1 : ¬q5 ≤ rexp v / 2) => have q75 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q74 (Cash.Proof.negLE _ _ _ q1) :); have q138 := (fun (q36 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q20 q13)) =>
     have q76 := (Cash.Proof.hadd _ _ _ _ _ q36 q75 (@Cash.Proof.both ℝ _ q20 q13 _ _ q14 _ _ (@Cash.Proof.left1 ℝ _ q14 q19 _ _ q14 (@Cash.Proof.cLeaf ℝ _ q16 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q14)) (@Cash.Proof.aj ℝ _ q13 _)
     (@Cash.Proof.aj ℝ _ q14 _)) :); have q77 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q67 q76 (@Cash.Proof.both ℝ _ _ _ q14 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q14) (@Cash.Proof.right0 ℝ _ q13 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q13)
     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q136 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q77 q126 q135 :); have q137 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q47 q136
     (@Cash.Proof.both ℝ _ _ _ q89 q109 _ _ _ (@Cash.Proof.cLeaf ℝ _ q44 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q41 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q137 :) :);
     have q166 := (fun (q139 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q29 q30)) => have q140 := (Cash.Proof.hadd _ _ _ _ _ q139 q75 (@Cash.Proof.both ℝ _ q29 q30 _ _ q28 _ _ (@Cash.Proof.left1 ℝ _ q28 q19 _ _ q28
     (@Cash.Proof.cLeaf ℝ _ q16 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q28)) (@Cash.Proof.aj ℝ _ q30 _) (@Cash.Proof.aj ℝ _ q28 _)) :); have q141 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q67 q140
     (@Cash.Proof.both ℝ _ _ _ q28 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q28) (@Cash.Proof.right0 ℝ _ q30 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q30) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
     have q164 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q141 q162 q163 :); have q165 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q47 q164 (@Cash.Proof.both ℝ _ _ _ q89 q109 _ _ _ (@Cash.Proof.cLeaf ℝ _ q44 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q41 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q165 :) :); (Or.elim (Or.imp q23 q34 (And.right q35)) q138 q166 :)
   exact Classical.byContradiction q168)

end Bounds

variable {ι : K →+* F} {b : Band} {m : ℕ} {x : Desk P α} {f : α → Fin k → 𝓞 K}

theorem tag_roll (h : Mark ι b m x f) (n i) :
    PowerTag ι b m x (fun a => roll n (f a) i) := by
  induction i with
  | zero => simpa [roll] using (PowerTag.const x (0 : 𝓞 K))
  | succ i ih =>
    by_cases e : i < k
    · simp_rw [step _ _ e]
      exact (ih.mul_const n).add (h ⟨i,e⟩)
    · simp_rw [roll,dif_neg e,add_zero]
      exact ih.mul_const n


theorem tag_digit (h : Mark ι b m x f) {n : ℕ}
    (v : x.Vanish (fun a => roll n (f a) k)) :
    Mark ι b m x (fun a => digit n (f a)) :=
  fun i => (tag_roll h n i).sub
    (v.comp (fun z => HR.approx (mirror n k i z))).powerTag

end Cashbox

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
