-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.Modular.Mixture
public import OAI.NumberTheory.RankCircuits.Cash
public import Mathlib.Analysis.Normed.Group.AddCircle

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

structure Pattern (V : Type) where
  Y : Type
  [finiteY : Fintype Y]
  L : Layout V Y
  pat : Y → ℕ
  bit : ∀ y, pat y ≤ 1
  hits : ∃ y, pat y = 1

attribute [instance] Pattern.finiteY

structure Tune (V : Type) extends Pattern V where
  /-- Copies per broadcast bit -/
  c : ℕ
  cpos : 0 < c
  /-- Cost per pattern copy -/
  m : ℝ
  mpos : 0 < m
  /-- Precision penalty -/
  μ : ℝ
  μpos : 0 < μ

namespace Pattern
variable {V : Type} (P : Pattern V)

/-- cost expansion coefficient -/
def C : ℕ := max 1 (Nat.clog 2 (Fintype.card P.Y))

def rat (n) (yy : Fin n → P.Y) : ℚ := tpow (fun y => (P.pat y : ℚ)) n yy

end Pattern

/-- The circle reduction map. -/
def res : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' _

/-- Reduction of rationals. -/
def resQ : ℚ →+ UnitAddCircle := res.comp (Rat.castHom ℝ).toAddMonoidHom

def err (τ : ℕ) : ℝ := (2 ^ τ)⁻¹

@[simp] lemma err_pos (τ) : 0 < err τ := by (set_option backward.isDefEq.respectTransparency false in
                                             let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                             have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                             let q5 : ℝ := 2 ^ τ
                                             have q7 := fun (q2 : 0 < q5⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ q5 q5 _ _ (@Cash.Proof.normAtom ℝ _ q5)
                                               (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q2
                                             let q9 := Cash.Proof.pre q5 1 Cash.Proof.eps
                                             have q10 := @Cash.Proof.cLeaf ℝ q3 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q5) q10
                                             let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                                             have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q11 (@Cash.Proof.azl ℝ q3 q12)
                                             have q15 := fun (q8 : q5 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 q8
                                             have q16 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 q5))
                                             let q18 := Cash.Proof.pre q5⁻¹ 1 Cash.Proof.eps
                                             have q21 := fun (q19 : 0 ≤ q5⁻¹) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ q5 q5 _ _ (@Cash.Proof.normAtom ℝ q3 q5)
                                               (@Cash.Proof.normAtom ℝ q3 q5) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q19
                                             have q24 := fun (q22 : q5 < 0) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 q22
                                             have q25 := Or.imp q21 q24 (And.left (@Cash.Rules.inv_rule ℝ q3 q5))
                                             have q29 := fun (q27 : @LT.lt ℝ _ 0 (2 ^ τ)) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q5) (@Cash.Proof.normNeg ℝ _ _ _ _
                                               (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q27
                                             have q31 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                             have q32 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 2) q31
                                             have q33 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                             have q34 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q32 q33
                                             have q36 := fun (q30 : @LE.le ℝ _ 2 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q34 q30
                                             have q37 := And.left (And.right (@Cash.Rules.powFacts ℝ q3 2 τ))
                                             have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                             have q40 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q39
                                             have q41 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                             have q43 := fun (q38 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.ge (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } Cash.Proof.eps)) =>
                                               have q42 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q38 q40 q41 :); (Cash.Proof.hfalse q42 :)
                                             have q44 := @Cash.Proof.cLeaf ℝ q3 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q46 := fun (q26 : Cash.Proof.Holds Cash.Proof.Kind.gt q12) => have q45 := (Cash.Proof.hadd _ _ _ _ _ q26 (Or.resolve_right (Or.imp q29 q36 q37) q43) q44 :); (Cash.Proof.hfalse q45 :)
                                             have q47 := @Cash.Proof.cLeaf ℝ q3 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (q5⁻¹)) q47
                                             have q49 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q18)
                                             have q50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q48 q49
                                             have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q18) rfl
                                             have q58 := fun (q1 : ¬0 < err τ) => have q51 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q50 (Cash.Proof.negLT _ _ _ q1) :); have q52 := (Cash.Proof.heq _ _
                                               (Or.resolve_right q25 q46) q51 q47 :); have q55 := (fun (q17 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q18)) => have q54 := (Cash.Proof.hadd _ _ _ _ _ q17
                                               (Cash.Proof.heqMul _ _ _ q52 q53) q47 :); (Cash.Proof.hfalse q54 :) :); have q56 := (Or.resolve_left (Or.imp q7 q15 (And.left q16)) q55 :); have q57 := (Cash.Proof.hadd _ _ _ _ _ q56
                                               (Or.resolve_right (Or.imp q29 q36 q37) q43) q44 :); (Cash.Proof.hfalse q57 :)
                                             exact Classical.byContradiction q58)


variable {V X : Type}

namespace Pattern

open Modular

def Answers (P : Pattern V) (L : Layout V X) (u : X → UnitAddCircle)
    (τ n k r : ℕ) : Prop :=
  ∃ f : X × (Fin n → P.Y) → ℚ, Mixture k r (L.prod (P.L.pow n)) f ∧
    ∀ x, ‖u x - resQ (∑ y, f (x,y) * P.rat n y)‖ ≤ err τ

variable {P : Pattern V} {L : Layout V X} {u : X → UnitAddCircle} {τ n k r : ℕ}
  [Fintype V]

lemma Answers.succ (h : P.Answers L u τ n k r) : P.Answers L u τ (n+1) k r := by
  classical
  obtain ⟨y,hy⟩ := P.hits
  obtain ⟨f,hf,he⟩ := h
  let L' := L.prod (P.L.pow (n+1))
  have ha : L'.Local (L.prod (P.L.pow n)) (fun a => (a.1, Fin.tail a.2)) :=
    fun _ _ _ e => ⟨e.1, fun _ => e.2 _⟩
  have hb : L'.Local P.L (fun a => a.2 0) := fun _ _ _ e => e.2 _
  have hc : L'.Local P.L (fun _ => y) := fun _ _ _ _ => Layout.refl ..
  refine ⟨_, (hf.pull ha).mul (Pure.eq hb hc).mix, fun x => ?_⟩
  rw [← (Fin.consEquiv (fun _ => P.Y)).sum_comp, Fintype.sum_prod_type_right]
  simpa [rat, tpow_apply, Fin.prod_univ_succ, hy, Fin.consEquiv] using he x


lemma Answers.mono {n' k' r'} (h : P.Answers L u τ n k r)
    (hn : n ≤ n') (hk : k ≤ k') (hr : r ≤ r') : P.Answers L u τ n' k' r' := by
  induction n', hn using Nat.le_induction with
  | base => obtain ⟨f,hf,e⟩ := h; exact ⟨f,hf.mono hk hr,e⟩
  | succ n _ ih => exact ih.succ

end Pattern

variable {I : Type} [Fintype I] {d τ : ℕ}

lemma err_sum {f : I → UnitAddCircle} (h : ∀ i, ‖f i‖ ≤ err (τ+d))
    (hd : Fintype.card I ≤ 2^d) : ‖∑ i, f i‖ ≤ err τ := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => h i)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold err
  rw [pow_add, mul_inv]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 : ℝ := Nat.cast (Fintype.card I)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 : ℝ := 2 ^ τ
   let q5 : ℝ := 2 ^ d
   let q6 := q4⁻¹
   let q8 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q9 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q10 := @Cash.Proof.cLeaf ℝ q8 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q5) q10
   let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
   have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q11 (@Cash.Proof.azl ℝ q8 q12)
   have q15 := fun (q7 : q5 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q13 q7
   have q17 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q5) (@Cash.Proof.normAtom ℝ q8 q5) (@Cash.Proof.normAtom ℝ q8 (q5⁻¹))
   let q18 := Cash.Proof.pre q5⁻¹ 1 Cash.Proof.eps
   have q19 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q18)
   have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
   have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q5) q17 q20
   let q22 := Cash.Proof.pre q5 1 q18
   have q23 := @Cash.Proof.cLeaf ℝ q8 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) (Cash.Proof.normNeg _ _ _ q21 q23) (@Cash.Proof.aj ℝ _ _ _)
   have q26 := fun (q16 : q5 * q5⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q24 q16
   have q27 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 q5))
   have q31 := fun (q29 : @LT.lt ℝ _ 0 (2 ^ d)) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q8)
     (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q29
   have q33 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q8 2) q33
   have q35 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
   have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q34 q35
   have q38 := fun (q32 : @LE.le ℝ _ 2 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q36 q32
   have q39 := And.left (And.right (@Cash.Rules.powFacts ℝ q8 2 d))
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q42 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q41
   have q43 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q45 := fun (q40 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.ge (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } Cash.Proof.eps)) => have q44 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q40 q42 q43 :);
     (Cash.Proof.hfalse q44 :)
   have q46 := @Cash.Proof.cLeaf ℝ q8 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q48 := fun (q28 : Cash.Proof.Holds Cash.Proof.Kind.eq q12) => have q47 := (Cash.Proof.hadd _ _ _ _ _ q28 (Or.resolve_right (Or.imp q31 q38 q39) q45) q46 :); (Cash.Proof.hfalse q47 :)
   have q49 := Or.resolve_left (Or.imp q15 q26 (And.right (And.right q27))) q48
   let q50 := Cash.Proof.pre q6 1 Cash.Proof.eps
   have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q50) rfl
   have q52 := @Cash.Proof.preR ℝ _ q6 q22 Cash.Proof.eps q22 1 (@Cash.Proof.epsR ℝ q8 q22)
   have q53 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q52 (@Eq.refl Bool true)
   let q54 := Cash.Proof.pre q6 1 q22
   have q55 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q50) (Cash.Proof.leaf ⟨0, 1, 0⟩ q54)
   have q56 := Cash.Proof.heqMul _ _ _ q49 (Cash.Proof.mulL _ _ _ _ _ _ q51 q53 q55)
   have q57 := @Cash.Proof.sendCmp ℝ q8 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge (Fintype.card I) (2 ^ d) hd
   have q58 := Eq.trans (@Cash.Rules.castNatPow ℝ q8 2 d) (@Cash.Proof.normAtom ℝ q8 q5)
   have q59 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q60 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) q59
   have q61 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
   have q62 := Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q58 q60 q61) q57
   have q65 := fun (q63 : 0 < q4⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ q4 q4 _ _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normAtom ℝ _ q4)
     (@Cash.Proof.normAtom ℝ _ q6)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q63
   let q67 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q68 := @Cash.Proof.cLeaf ℝ q8 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q69 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q4) q68
   let q70 := Cash.Proof.leaf ⟨0, 1, 0⟩ q67
   have q71 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q69 (@Cash.Proof.azl ℝ q8 q70)
   have q73 := fun (q66 : q4 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q71 q66
   have q74 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 q4))
   have q78 := fun (q76 : @LT.lt ℝ _ 0 (2 ^ τ)) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q8)
     (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q76
   have q79 := And.left (And.right (@Cash.Rules.powFacts ℝ q8 2 τ))
   have q80 := @Cash.Proof.cLeaf ℝ q8 q67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q82 := fun (q75 : Cash.Proof.Holds Cash.Proof.Kind.ge q70) => have q81 := (Cash.Proof.hadd _ _ _ _ _ q75 (Or.resolve_right (Or.imp q78 q38 q79) q45) q80 :); (Cash.Proof.hfalse q81 :)
   have q83 := Or.resolve_right (Or.imp q65 q73 (And.left q74)) q82
   have q86 := fun (q84 : 0 < q5⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ q17 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q84
   have q89 := fun (q87 : q5 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 q87
   have q92 := fun (q90 : Cash.Proof.Holds Cash.Proof.Kind.ge q12) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q12 _ _ q90 (Or.resolve_right (Or.imp q31 q38 q39) q45) q46)
   have q93 := Or.resolve_right (Or.imp q86 q89 (And.left q27)) q92
   have q94 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q18)
   have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q94 rfl
   have q96 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q18)
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q6 _ _ _ 1 q96) (@Eq.refl Bool true)
   have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q6 _ _ _ 1 q19) (@Eq.refl Bool true)
   let q99 := Cash.Proof.pre q6 1 (Cash.Proof.pre q2 1 q18)
   have q100 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q99) (Cash.Proof.leaf ⟨1, 0, 0⟩ q54)
   have q101 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q62 (Cash.Proof.hmul _ _ _ _ _ q83 q93 q95) (Cash.Proof.mulL _ _ _ _ _ _ q97 q98 q100)
   have q102 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.invOther ℝ _ q4 q4 _ _ (@Cash.Proof.normAtom ℝ q8 q4) (@Cash.Proof.normAtom ℝ q8 q4) (@Cash.Proof.normAtom ℝ _ q6)) (@Cash.Proof.normAtom ℝ q8 (q5⁻¹)) q95
   have q103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q6 _ _ _ 1 q96) rfl
   have q104 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) q102 q103
   have q105 := @Cash.Proof.cLeaf ℝ q8 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q106 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q6) q105
   have q107 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q99) (Cash.Proof.leaf ⟨0, 1, 0⟩ q50)
   have q111 := fun (q1 : ¬q2 * (q4⁻¹ * q5⁻¹) ≤ q6) => have q108 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q104 q106 q107) (@Cash.Proof.negLE ℝ _ _ q6 q1) :);
     have q109 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q101 q108 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.cLeaf ℝ _ q99 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) :);
     have q110 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q56 q109 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q54 _ _ (@Eq.refl Bool true)) q105 (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q110 :)
   exact Classical.byContradiction q111)

def Tiny (u : X → UnitAddCircle) (τ : ℕ) : Prop := ∀ x, ‖u x‖ ≤ err τ

namespace Tune

def Answer (P : Tune V) (L : Layout V X) (u : X → UnitAddCircle)
    (τ n : ℕ) : Prop :=
  P.Answers L u τ n (τ + P.C*n) (n / P.c)

def Serves (P : Tune V) (L : Layout V X) (u : X → UnitAddCircle)
    (τ : ℕ) (b : ℝ) : Prop :=
  Tiny u τ ∨ ∃ n : ℕ, P.m * n ≤ b ∧ P.Answer L u τ n


variable {P : Tune V} {L : Layout V X} {u : X → UnitAddCircle} {n : ℕ} {b : ℝ}

lemma Serves.mono {b'} (h : P.Serves L u τ b) (le : b ≤ b') : P.Serves L u τ b' := by
  rcases h with h | ⟨n,c,h⟩
  · exact .inl h
  · exact .inr ⟨n,c.trans le,h⟩

lemma serves_limit (h : ∀ b', b < b' → P.Serves L u τ b') : P.Serves L u τ b := by
  classical
  by_cases ht : Tiny u τ
  · exact .inl ht
  obtain ⟨n,_,h'⟩ := (h (b+1) (by (set_option backward.isDefEq.respectTransparency false in
                                   let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                   have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                   have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAdd ℝ _ b _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) (@Cash.Proof.normOne ℝ _)
                                     (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))) (Cash.Proof.right1 _ _ _ _ _ q3 q4)
                                   have q7 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q9 := fun (q1 : ¬b < b + 1) => have q6 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q5 (Cash.Proof.negLT _ _ _ q1) :); have q8 := (Cash.Proof.hadd _ _ _ _ _ q6 (@Cash.Proof.hpos ℝ q2
                                     (⟨1, 0, 0⟩) rfl) q7 :); (Cash.Proof.hfalse q8 :)
                                   exact Classical.byContradiction q9))).resolve_left ht
  let hex : ∃ n, P.Answer L u τ n := ⟨_,h'⟩
  refine .inr ⟨_, ?_, Nat.find_spec hex⟩
  refine le_of_forall_gt_imp_ge_of_dense (fun b' hb' => ?_)
  obtain ⟨n',hn',ha'⟩ := (h b' hb').resolve_left ht
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre P.m 1 Cash.Proof.eps))
   have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 P.m) q3 q4
   have q6 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q5 (@mpos V P)
   have q7 := @Cash.Proof.sendCmp ℝ q2 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge (Nat.find hex) n' (Nat.find_min' hex ha')
   have q8 := @Cash.Proof.normAtom ℝ q2 (Nat.cast (Nat.find hex))
   have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast (Nat.find hex)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q10 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n') 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast (Nat.find hex)) 1 Cash.Proof.eps))
   have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n')) (Cash.Proof.normNeg _ _ _ q8 q9) q10
   have q12 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Nat.cast n') 1 Cash.Proof.eps)
   have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL P.m _ _ _ 1 q12) rfl
   have q14 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Nat.cast (Nat.find hex)) 1 Cash.Proof.eps)
   have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL P.m _ _ _ 1 q14) rfl
   have q16 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre P.m 1 (Cash.Proof.pre (Nat.cast (Nat.find hex)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre P.m 1 (Cash.Proof.pre
     (Nat.cast n') 1 Cash.Proof.eps)))
   have q17 := Cash.Proof.hmul _ _ _ _ _ q6 (Cash.Proof.certify _ _ _ _ q11 q7) (Cash.Proof.mulR _ _ _ _ _ _ q15 q13 q16)
   have q18 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b' 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 b') q18
   have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL P.m _ _ _ 1 q14) rfl
   have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 P.m) q8 q20
   have q22 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre P.m 1 (Cash.Proof.pre (Nat.cast (Nat.find hex)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b' 1 Cash.Proof.eps))
   have q24 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre P.m 1 (Cash.Proof.pre (Nat.cast n') 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 P.m) (@Cash.Proof.normAtom ℝ q2 (Nat.cast n')) q13) q24
   have q26 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b' 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre P.m 1 (Cash.Proof.pre (Nat.cast n') 1 Cash.Proof.eps)))
   have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b') q25 q26
   have q28 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 hn'
   have q31 := fun (q1 : ¬P.m * Nat.cast (Nat.find hex) ≤ b') => have q23 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q21 q19 q22) (Cash.Proof.negLE _ _ _ q1) :);
     have q29 := (Cash.Proof.hadd _ _ _ _ _ q23 q28 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
     have q30 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q17 q29 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q24 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q30 :)
   exact Classical.byContradiction q31)

open Modular

variable [Fintype V] [Nonempty V]

lemma Serves.answer (h : P.Serves L u τ b) (hb : b < P.m * (n + (1:ℝ))) :
    P.Answer L u τ n := by
  rcases h with h | ⟨n',b',h⟩
  · refine ⟨_, ((Pure.const _ Small.zero).mix.mono le_rfl (Nat.zero_le _)), ?_⟩
    simpa [Tiny] using h
  · have hle : n' ≤ n := by (set_option backward.isDefEq.respectTransparency false in
                             let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                             have q3 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q5 := Cash.Proof.both _ _ _ _ _ _ _ q3 q4 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                             have q6 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast n) Cash.Proof.eps) _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q5
                             have q7 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n') 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                             have q8 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n') 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                               (Nat.cast n) 1 Cash.Proof.eps))
                             have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n')) q6 (Cash.Proof.right0 _ _ _ _ _ q7 q8)
                             have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                             let q12 := Cash.Proof.pre P.m 1 Cash.Proof.eps
                             have q13 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)
                             have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 P.m) q11 q13
                             have q15 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q14 (@mpos V P)
                             have q16 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 q12) rfl
                             have q17 := Cash.Proof.preL (Nat.cast n') _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q12)
                             have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
                             have q19 := Cash.Proof.mulL _ _ _ _ _ _ q16 q18 (@Cash.Proof.aj ℝ _ _ _)
                             have q20 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q12)
                             have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q20 rfl
                             have q22 := Cash.Proof.mulL _ _ _ _ _ _ q19 q21 (@Cash.Proof.aj ℝ _ _ _)
                             have q24 := Cash.Proof.preR (Nat.cast n') _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q12)
                             have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
                             have q26 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 P.m) (@Cash.Proof.normAtom ℝ q2 (Nat.cast n')) q25
                             have q27 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast n') 1 q12) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) (Cash.Proof.normNeg _ _ _ q26 q27) (@Cash.Proof.ajs ℝ _ _ _)
                             have q29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q28 b'
                             have q30 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                             have q31 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) (@Cash.Proof.normOne ℝ q2) q30
                             have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q12) rfl
                             have q33 := Cash.Proof.preR (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q12)
                             have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
                             have q35 := Cash.Proof.mulR _ _ _ _ _ _ q32 q34 (@Cash.Proof.aj ℝ _ _ _)
                             have q36 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 P.m) q31 q35
                             have q37 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q37
                             have q39 := Cash.Proof.normSub _ _ _ _ _ q36 q38 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                             have q40 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q39 hb
                             have q41 := Cash.Proof.hadd _ _ _ _ _ q29 q40 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q37 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                             have q43 := fun (q1 : ¬n' ≤ n) => have q10 := (@Cash.Proof.sendGap ℝ q2 ℕ (Cash.embeddingNat ℝ) n n' rfl (Cash.Proof.negLE _ _ _ q1) :); have q23 := (Cash.Proof.hmul _ _ _ _ _
                               (Cash.Proof.certify _ _ _ _ q9 q10) q15 q22 :); have q42 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q23 q41 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                               (@Cash.Proof.cLeaf ℝ _ q12 _ _ rfl) q27 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q42 :)
                             exact Classical.byContradiction q43)
    exact Pattern.Answers.mono h hle (by gcongr) (by gcongr)


lemma serves_sum {u : I → X → UnitAddCircle}
    (hd : Fintype.card I ≤ 2^d) (h : ∀ i, P.Serves L (u i) (τ+d) b) :
    P.Serves L (fun x => ∑ i, u i x) τ (b + P.m * P.c * d) := by
  rcases lt_or_ge b 0 with hb | hb
  · refine .inl (fun x => err_sum (fun i => ?_) hd)
    rcases h i with ht | ⟨n,c,_⟩
    · exact ht x
    · exfalso; (set_option backward.isDefEq.respectTransparency false in
                let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre P.m 1 Cash.Proof.eps))
                have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 P.m) q3 q4
                have q6 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q5 (@mpos V P)
                have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                have q8 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q7 q8
                have q10 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 (@Cash.Rules.natNonneg ℝ q2 n)
                have q11 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)
                have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL P.m _ _ _ 1 q11) rfl
                have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q13
                have q15 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
                have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q14 q15
                have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 hb
                have q18 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre P.m 1 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 P.m) (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q12) q18
                have q20 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre P.m 1 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)))
                have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q19 q20
                have q22 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q21 c
                have q23 := Cash.Proof.hadd _ _ _ _ _ q17 q22 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
                have q24 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q6 q10 q12) q23 q18
                exact Classical.byContradiction (fun (q1 : ¬False) => Cash.Proof.hfalse q24))
  let n := ⌊b / P.m⌋₊
  refine .inr ⟨n + P.c*d, by (set_option backward.isDefEq.respectTransparency false in
                              let q2 : ℝ := Nat.cast P.c
                              let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                              let q5 : ℝ := Int.cast ⌊b / P.m⌋
                              let q6 := max q5 0
                              let q7 := Cash.Proof.pre q6 1 Cash.Proof.eps
                              have q8 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q6) q8
                              let q10 := Cash.Proof.pre q5 1 Cash.Proof.eps
                              let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                              let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                              have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q5) q9 (@Cash.Proof.aj ℝ q4 q11 q12)
                              have q15 := fun (q3 : q6 = q5) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q13 q3
                              have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q9 (@Cash.Proof.azl ℝ q4 q12)
                              have q19 := fun (q16 : q6 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q17 q16
                              have q20 := And.right (And.right (@Cash.Rules.max_rule ℝ q4 q5 0))
                              have q22 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Nat.cast d) 1 Cash.Proof.eps)
                              have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q22) rfl
                              have q24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 (Nat.cast d)) q23
                              have q25 := Cash.Proof.normAdd _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.realNFloor _) (@Eq.trans ℝ _ q6 _ (@Cash.Rules.castIntToNat ℝ _ _) (@Cash.Proof.normAtom ℝ q4 q6))) (Eq.trans
                                (@Cash.Rules.castNatMul ℝ q4 P.c d) q24) (@Cash.Proof.ajs ℝ _ _ _)
                              have q26 := Eq.trans (@Cash.Rules.castNatAdd ℝ q4 n (P.c * d)) q25
                              have q27 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre q2 1 (Cash.Proof.pre (Nat.cast d) 1 Cash.Proof.eps))
                              have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL P.m _ _ _ 1 q27) (@Eq.refl Bool true)
                              have q29 := @Cash.Proof.preL ℝ _ P.m Cash.Proof.eps q7 q7 1 (@Cash.Proof.epsL ℝ q4 q7)
                              have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 (@Eq.refl Bool true)
                              let q31 := Cash.Proof.pre P.m 1 (Cash.Proof.pre q2 1 (Cash.Proof.pre (Nat.cast d) 1 Cash.Proof.eps))
                              have q32 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre P.m 1 q7))
                              have q33 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 P.m) q26 (Cash.Proof.mulR _ _ _ _ _ _ q28 q30 q32)
                              have q34 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps)
                              have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL P.m _ _ _ 1 q34) rfl
                              have q36 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 P.m) (@Cash.Proof.normAtom ℝ q4 q2) q35
                              have q37 := Cash.Proof.preL P.m _ _ _ 1 (Cash.Proof.preL q2 _ _ _ 1 q22)
                              have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 (@Eq.refl Bool true)
                              have q39 := Cash.Proof.normMul _ _ _ _ _ q36 (@Cash.Proof.normAtom ℝ q4 (Nat.cast d)) q38
                              have q40 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b) q39 (@Cash.Proof.ajs ℝ _ _ _)
                              have q41 := @Cash.Proof.cLeaf ℝ q4 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q42 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q43 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q31) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                (Cash.Proof.pre b 1 Cash.Proof.eps)) Cash.Proof.z Cash.Proof.z Cash.Proof.z q41 q42 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                              have q44 := Cash.Proof.normSub _ _ _ _ _ q33 (Cash.Proof.normNeg _ _ _ q40 q43) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q41 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                              have q48 := fun (q46 : 0 < P.m⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4)
                                (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q46
                              let q50 := Cash.Proof.pre P.m 1 Cash.Proof.eps
                              have q51 := @Cash.Proof.cLeaf ℝ q4 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q52 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 P.m) q51
                              let q53 := Cash.Proof.leaf ⟨0, 1, 0⟩ q50
                              have q54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q52 (@Cash.Proof.azl ℝ q4 q53)
                              have q56 := fun (q49 : P.m ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q54 q49
                              have q57 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 P.m))
                              have q59 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                              have q60 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q50)
                              have q61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 P.m) q59 q60
                              have q62 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q61 (@mpos V P)
                              have q63 := @Cash.Proof.cLeaf ℝ q4 q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q65 := fun (q58 : Cash.Proof.Holds Cash.Proof.Kind.ge q53) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q58 q62 q63)
                              have q66 := Or.resolve_right (Or.imp q48 q56 (And.left q57)) q65
                              let q67 := Cash.Proof.pre P.m⁻¹ 1 Cash.Proof.eps
                              have q68 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q67)
                              have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL P.m _ _ _ 1 q68) (@Eq.refl Bool true)
                              have q70 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q67)
                              have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q70 rfl
                              have q72 := Cash.Proof.mulL _ _ _ _ _ _ q69 q71 (@Cash.Proof.ajs ℝ _ _ _)
                              have q75 := fun (q73 : P.m = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q54 q73
                              have q77 := Cash.Proof.preL P.m _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q67)
                              have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q77 rfl
                              have q79 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 P.m) (@Cash.Proof.normAtom ℝ q4 (P.m⁻¹)) q78
                              have q80 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre P.m 1 q67) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q81 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (Cash.Proof.normNeg _ _ _ q79 q80) (@Cash.Proof.aj ℝ _ _ _)
                              have q83 := fun (q76 : P.m * P.m⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q81 q76
                              have q86 := fun (q84 : Cash.Proof.Holds Cash.Proof.Kind.eq q53) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q84 q62 q63)
                              have q87 := Or.resolve_left (Or.imp q75 q83 (And.right (And.right q57))) q86
                              have q88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q7) rfl
                              have q89 := Cash.Proof.preR q6 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q67)
                              have q90 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL P.m _ _ _ 1 q89) (@Eq.refl Bool true)
                              have q91 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre P.m 1 (Cash.Proof.pre q6 1 q67)))
                              have q92 := Cash.Proof.heqMul _ _ _ q87 (Cash.Proof.mulL _ _ _ _ _ _ q88 q90 q91)
                              have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 rfl
                              have q94 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b) (@Cash.Proof.normAtom ℝ q4 (P.m⁻¹)) q93
                              have q95 := @Cash.Proof.cLeaf ℝ q4 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q96 := @Cash.Proof.normNeg ℝ _ q5 q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) (@Cash.Proof.normAtom ℝ q4 q5) q95
                              have q97 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 q67)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
                              have q98 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 b P.m) q94) q96 q97
                              have q99 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q98 (And.left (Cash.Rules.realFloor (b / P.m)))
                              have q100 := Cash.Proof.hadd _ _ _ _ _ q92 q99 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                              have q104 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
                              have q105 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b) q59 q104
                              have q106 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q105 hb
                              have q109 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q111 := fun (q1 : ¬P.m * Nat.cast (n + P.c * d) ≤ b + P.m * q2 * Nat.cast d) => have q45 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q44 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                have q101 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q45 q66 q72) q100 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ _)) :); have q103 := (fun
                                (q21 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q11 q12)) => have q102 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q21 q101 (@Cash.Proof.both ℝ _ q11 q12 _ _ _ _ _ q95
                                (@Cash.Proof.cLeaf ℝ _ q7 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q102 :) :); have q107 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _
                                (Cash.Proof.hmul _ _ _ _ _ q106 q66 q93) (Cash.Proof.hmul _ _ _ _ _ q45 q66 q72) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :);
                                have q108 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q107 q92 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :);
                                have q110 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Or.resolve_left (Or.imp q15 q19 q20) q103) q108 q109 :); (Cash.Proof.hfalse q110 :)
                              exact Classical.byContradiction q111), ?_⟩
  have H i : P.Answer L (u i) (τ+d) n :=
    (h i).answer (by (set_option backward.isDefEq.respectTransparency false in
                      let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                      have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                      let q4 := Cash.Proof.pre P.m 1 Cash.Proof.eps
                      let q5 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
                      have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 P.m) q3 (@Cash.Proof.azr ℝ q2 q5)
                      have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 (@mpos V P)
                      let q8 : ℝ := Int.cast ⌊b / P.m⌋
                      let q9 := Cash.Proof.pre q8 1 Cash.Proof.eps
                      have q10 := @Cash.Proof.cLeaf ℝ q2 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 q8) q10
                      let q12 := Cash.Proof.pre (max q8 0) 1 Cash.Proof.eps
                      have q13 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                      have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (max q8 0)) q11 q13
                      have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 (And.left (@Cash.Rules.max_rule ℝ q2 q8 0))
                      have q16 := @Cash.Proof.preL ℝ _ P.m Cash.Proof.eps q9 q9 1 (@Cash.Proof.epsL ℝ q2 q9)
                      have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q16 (@Eq.refl Bool true)
                      have q18 := @Cash.Proof.preL ℝ _ P.m Cash.Proof.eps q12 q12 1 (@Cash.Proof.epsL ℝ q2 q12)
                      have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 (@Eq.refl Bool true)
                      let q20 := Cash.Proof.pre P.m 1 q9
                      let q21 := Cash.Proof.pre P.m 1 q12
                      let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
                      have q23 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q20) q22
                      have q24 := Cash.Proof.hmul _ _ _ _ _ q7 q15 (Cash.Proof.mulR _ _ _ _ _ _ q17 q19 q23)
                      have q26 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 P.m) q26
                      let q28 := Cash.Proof.leaf ⟨0, 1, 0⟩ q4
                      have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q27 (@Cash.Proof.azl ℝ q2 q28)
                      have q31 := fun (q25 : P.m = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q29 q25
                      let q33 := Cash.Proof.pre P.m⁻¹ 1 Cash.Proof.eps
                      have q34 := Cash.Proof.preL P.m _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q33)
                      have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                      have q36 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 P.m) (@Cash.Proof.normAtom ℝ q2 (P.m⁻¹)) q35
                      have q37 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre P.m 1 q33) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q36 q37) (@Cash.Proof.aj ℝ _ _ _)
                      have q40 := fun (q32 : P.m * P.m⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q38 q32
                      have q41 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 P.m))
                      have q43 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q45 := fun (q42 : Cash.Proof.Holds Cash.Proof.Kind.eq q28) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q42 q7 q43)
                      have q46 := Or.resolve_left (Or.imp q31 q40 (And.right (And.right q41))) q45
                      have q47 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre b 1 Cash.Proof.eps)
                      have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
                      have q49 := Cash.Proof.preR b _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q33)
                      have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL P.m _ _ _ 1 q49) rfl
                      have q51 := Cash.Proof.mulL _ _ _ _ _ _ q48 q50 (@Cash.Proof.aj ℝ _ _ _)
                      have q52 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre b 1 Cash.Proof.eps)
                      have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q52 rfl
                      let q54 := Cash.Proof.pre b 1 q33
                      let q55 := Cash.Proof.pre P.m 1 q54
                      have q56 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q55) (@Eq.refl Bool true)
                      have q57 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q55)
                      have q58 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q46 q51) (Cash.Proof.mulL _ _ _ _ _ _ q53 q56 q57)
                      have q59 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q33)
                      have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 rfl
                      have q61 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) (@Cash.Proof.normAtom ℝ q2 (P.m⁻¹)) q60
                      have q62 := @Cash.Proof.cLeaf ℝ q2 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q63 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q2 b P.m) q61) q62
                      have q64 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ q8 _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q8) (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.ajs ℝ _ _ _)) q63 (@Cash.Proof.aj ℝ _ _ _)
                      have q65 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q64 (And.right (Cash.Rules.realFloor (b / P.m)))
                      have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q4) rfl
                      have q67 := @Cash.Proof.preR ℝ _ P.m q9 Cash.Proof.eps q9 1 (@Cash.Proof.epsR ℝ q2 q9)
                      have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 (@Eq.refl Bool true)
                      let q69 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
                      have q70 := Cash.Proof.mulL _ _ _ _ _ _ q66 q68 (@Cash.Proof.ajs ℝ q2 q5 q69)
                      have q71 := Cash.Proof.preR P.m _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q54)
                      have q72 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q71 rfl
                      have q73 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.node q69 q5) (Cash.Proof.leaf ⟨0, 1, 0⟩ q55)
                      have q74 := Cash.Proof.hmul _ _ _ _ _ q65 q7 (Cash.Proof.mulL _ _ _ _ _ _ q70 q72 q73)
                      have q75 := Cash.Proof.normAdd _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.realNFloor _) (@Eq.trans ℝ _ _ _ (@Cash.Rules.castIntToNat ℝ _ _) (@Cash.Proof.normAtom ℝ q2 (max q8 0)))) (@Cash.Proof.normOne ℝ q2)
                        (@Cash.Proof.ajs ℝ _ _ _)
                      have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q4) rfl
                      have q77 := Cash.Proof.mulR _ _ _ _ _ _ q76 q19 (@Cash.Proof.ajs ℝ q2 q5 q22)
                      have q78 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 P.m) q75 q77
                      have q79 := @Cash.Proof.cLeaf ℝ q2 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q80 := @Cash.Proof.both ℝ _ q22 q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q21) q28 Cash.Proof.z Cash.Proof.z Cash.Proof.z q79 q26 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                      have q81 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) (Cash.Proof.normNeg _ _ _ q78 q80) (@Cash.Proof.aj ℝ _ _ _)
                      have q86 := fun (q1 : ¬b < P.m * (Nat.cast n + 1)) => have q82 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q81 (Cash.Proof.negLT _ _ _ q1) :); have q83 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q74 q82
                        (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.both ℝ _ q69 q5 _ q28 _ _ _ (@Cash.Proof.aj ℝ _ q69 _) q26 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                        have q84 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q58 q83 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q55 _ _
                        (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ _)) :); have q85 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q24 q84 (@Cash.Proof.both ℝ _ _ q22 q69 _ _ _ _
                        (@Cash.Proof.cLeaf ℝ _ q20 _ _ (@Eq.refl Bool true)) q79 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q85 :)
                      exact Classical.byContradiction q86))
  apply Pattern.Answers.mono (n := n) (k := τ+d + P.C*n) (r := d+n/P.c)
  · choose f hf he using H
    refine ⟨fun a => ∑ i, f i a, ?_, ?_⟩
    · choose z hz e using fun i => (hf i).padded
      refine ⟨I × Fin (2^(n/P.c)), inferInstance, _, ?_, fun i => hz i.1 i.2, ?_⟩
      · rw [Fintype.card_prod, Fintype.card_fin, pow_add]; gcongr
      · simp only [e, Fintype.sum_prod_type, implies_true]
    · intro x
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm, map_sum, ← Finset.sum_sub_distrib]
      exact err_sum (fun i => he i x) hd
  · omega
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := Pattern.C P.toPattern
     let q3 := τ + q2 * (n + P.c * d)
     let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q5 : ℝ := Nat.cast (Nat.clog 2 (Fintype.card P.Y))
     have q6 := And.left (@Cash.Rules.max_rule ℝ q4 (Nat.cast 1) q5)
     have q7 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 1) q7
     let q9 := max (Nat.cast 1) q5
     have q10 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q9 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q9) q8 q10
     have q12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 q6
     have q13 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     have q14 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q4) (@Cash.Proof.normOne ℝ q4) q13
     have q15 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q14 q7
     have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast P.c)) q15 (@Cash.Proof.ajs ℝ _ _ _)
     have q17 := @Cash.Proof.sendGap ℝ q4 ℕ (Cash.embeddingNat ℝ) 0 P.c rfl (@cpos V P)
     have q18 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q16 q17) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q7 (@Cash.Proof.azl ℝ _ _))
     have q19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast P.c)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
       (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q4 P.c)
     have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     let q21 : ℝ := Cash.Proof.pre (Nat.cast d) 1 Cash.Proof.eps
     have q22 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q21)
     have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast d)) q20 q22
     have q24 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 (@Cash.Rules.natNonneg ℝ q4 d)
     have q25 := Cash.Proof.preL (Nat.cast P.c) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q21)
     have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
     have q27 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) q12 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q7 (@Cash.Proof.azl ℝ _ _))
     let q28 := Cash.Proof.pre (Nat.cast P.c) 1 q21
     have q29 := Cash.Proof.preR q9 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q28)
     have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 (@Eq.refl Bool true)
     have q31 := Cash.Proof.hmul Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q19 q24 q26) q27 q30
     have q32 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) q31 (@Cash.Proof.aj ℝ _ _ _)
     have q33 := Eq.trans (@Cash.Rules.castNatMax ℝ _ _ _) (@Cash.Proof.normAtom ℝ q4 q9)
     have q34 := Eq.trans (Cash.Rules.realNFloor (b / P.m)) (@Eq.trans ℝ _ _ _ (@Cash.Rules.castIntToNat ℝ _ _) (@Cash.Proof.normAtom ℝ _ _))
     let q35 : ℝ := Cash.Proof.pre (max (Int.cast ⌊b / P.m⌋) 0) 1 Cash.Proof.eps
     have q36 := Cash.Proof.preL q9 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q35)
     have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 (@Eq.refl Bool true)
     have q38 := Eq.trans (@Cash.Rules.castNatMul ℝ q4 q2 n) (Cash.Proof.normMul _ _ _ _ _ q33 q34 q37)
     have q39 := Cash.Proof.normAdd _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.castNatAdd ℝ _ τ d) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ q4 (Nat.cast d)) (@Cash.Proof.aj ℝ _ _ _))) q38
       (@Cash.Proof.ajs ℝ _ _ _)
     have q40 := Eq.trans (@Cash.Rules.castNatAdd ℝ q4 (τ + d) (q2 * n)) q39
     have q41 := Eq.trans (@Cash.Rules.castNatAdd ℝ q4 n (P.c * d)) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ q34 (@Eq.trans ℝ _ _ _ (@Cash.Rules.castNatMul ℝ _ _ d) (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast P.c))
       (@Cash.Proof.normAtom ℝ q4 (Nat.cast d)) q26)) (@Cash.Proof.aj ℝ _ _ _))
     have q42 := @Cash.Proof.preL ℝ _ q9 Cash.Proof.eps q28 q28 1 (@Cash.Proof.epsL ℝ q4 q28)
     have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 (@Eq.refl Bool true)
     let q44 := Cash.Proof.pre q9 1 q35
     let q45 := Cash.Proof.pre q9 1 q28
     let q46 := Cash.Proof.leaf ⟨1, 0, 0⟩ q45
     have q47 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q44) q46
     have q48 := Cash.Proof.normMul _ _ _ _ _ q33 q41 (Cash.Proof.mulR _ _ _ _ _ _ q37 q43 q47)
     have q49 := Eq.trans (@Cash.Rules.castNatMul ℝ q4 q2 (n + P.c * d)) q48
     have q50 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast τ)) q49 (@Cash.Proof.ajs ℝ _ _ _)
     have q51 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (Eq.trans (@Cash.Rules.castNatAdd ℝ _ τ _) q50) (@Cash.Proof.normOne ℝ q4) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ q46 _ _ _ _ (@Cash.Proof.ajs ℝ _ q46 _)
       (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have q52 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Nat.cast τ) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q53 := @Cash.Proof.cLeaf ℝ q4 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q54 := @Cash.Proof.cLeaf ℝ q4 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q55 := Cash.Proof.leaf ⟨0, 1, 0⟩ q45
     have q56 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q46 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q55 Cash.Proof.z Cash.Proof.z Cash.Proof.z q7 q54 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q57 := Cash.Proof.both _ _ _ _ _ _ _ q56 q53 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q58 := Cash.Proof.both _ _ _ _ _ _ _ q57 q52 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q59 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast q3) Cash.Proof.eps) _ _ q51 q58
     have q60 := Cash.Proof.normSub _ _ _ _ _ q40 q59 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q53 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q52 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have q64 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 q28) rfl
     have q65 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q28) q46
     have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 q21) rfl
     have q68 := Cash.Proof.mulL _ _ _ _ _ _ q67 q26 (@Cash.Proof.ajs ℝ _ _ _)
     let q70 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
     have q71 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q70
     have q72 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q70) (Cash.Proof.leaf ⟨0, 1, 0⟩ q21)
     have q74 := @Cash.Proof.cLeaf ℝ q4 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q75 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q55 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q55 q7 (@Cash.Proof.azl ℝ q4 q55)
     have q76 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q70 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q55) q55 (Cash.Proof.node q55 q70) q75 (@Cash.Proof.aj ℝ q4 q55 q70)
     have q77 := Cash.Proof.both _ _ _ _ _ _ _ q76 q74 (@Cash.Proof.azr ℝ q4 (Cash.Proof.node q55 q70))
     have q80 := fun (q1 : ¬τ + d + q2 * n ≤ q3) => have q61 := (Cash.Proof.certify _ _ _ _ q60 (@Cash.Proof.sendGap ℝ _ ℕ _ q3 _ (@Eq.refl Bool true) (@Cash.Proof.negLE ℕ _ _ q3 q1)) :);
       have q62 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q32 q61 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q56 (@Cash.Proof.azl ℝ _ _)) :); have q63 := (Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q18 q62 q26 :);
       have q66 := (Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q12 q63 (Cash.Proof.mulL _ _ _ _ _ _ q64 q43 q65) :); have q69 := (Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.certify _ _ _ _ q16 q17) q62 q68 :);
       have q73 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) q69 (Cash.Proof.right0 _ _ _ _ _ q71 q72) :); have q78 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q73 q61 q77 :);
       have q79 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q66 q78 (@Cash.Proof.both ℝ _ q46 _ q55 q70 _ _ _ q54 (@Cash.Proof.cLeaf ℝ _ q28 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :);
       (Cash.Proof.hfalse q79 :)
     exact Classical.byContradiction q80)
  · rw [Nat.add_mul_div_left _ _ P.cpos]
    omega


end Tune

lemma bounded_factors [Fintype V] [Nonempty V]
    {L : Layout V X} {g : X → ℕ} {a : ℕ}
    (h : L.Pure g) (ha : ∀ x, g x ≤ a) :
    ∃ f : V → X → ℕ, (∀ i, L.At i (f i)) ∧ (∀ i x, f i x ≤ a) ∧
      ∀ x, g x = ∏ i, f i x := by
  obtain ⟨f,hf,e⟩ := h.factor_all
  refine ⟨fun i x => min (f i x) a, fun i x y h => by simp only [hf i x y h],
    fun _ _ => min_le_right .., fun x => ?_⟩
  rcases Nat.eq_zero_or_pos (g x) with h|h
  · refine le_antisymm (by omega) ?_
    rw [e]
    exact Finset.prod_le_prod' (fun _ _ => min_le_left ..)
  rw [e]
  refine Finset.prod_congr rfl (fun i hi => (min_eq_left ?_).symm)
  exact (Nat.le_of_dvd h (by rw [e]; exact Finset.dvd_prod_of_mem _ hi)).trans (ha x)

/-- Zero-one valued pure. -/
def Box (L : Layout V X) (g : X → ℕ) : Prop :=
  L.Pure g ∧ ∀ x, g x ≤ 1

open Modular

lemma Box.small [Fintype V] [Nonempty V] {L : Layout V X} {g : X → ℕ} (h : Box L g) :
    Pure 0 L (fun x => g x) := by
  obtain ⟨f,hf,h1,e⟩ := bounded_factors h.1 h.2
  refine Pure.iff.mpr ⟨fun i x => f i x, fun i x y h => by simp only [hf i x y h],
    fun i x => ⟨by (set_option backward.isDefEq.respectTransparency false in
                    let q2 : ℚ := Nat.cast (f i x)
                    let q4 : (Cash.Proof.Setup ℚ) := { f := Rat.instField, o := Rat.linearOrder, h := Rat.instIsStrictOrderedRing }
                    have q5 := @Cash.Proof.cLeaf ℚ q4 (Cash.Proof.pre |q2| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℚ q4 (|q2|)) q5
                    let q7 : ℚ := Cash.Proof.pre (Nat.cast (f i x)) 1 Cash.Proof.eps
                    let q8 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |q2| 1 Cash.Proof.eps)
                    have q9 := @Cash.Proof.aj ℚ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) q8
                    have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℚ q4 (Nat.cast (f i x))) q6 q9
                    have q12 := fun (q3 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q10 q3
                    have q14 := @Cash.Proof.cLeaf ℚ q4 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℚ q4 (Nat.cast (f i x))) q14
                    have q16 := @Cash.Proof.aj ℚ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) q8
                    have q18 := fun (q13 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q15 q6 q16) q13
                    have q19 := And.right (And.right (@Cash.Rules.abs_rule ℚ q4 q2))
                    have q21 := @Cash.Proof.sendCmp ℚ q4 ℕ (Cash.embeddingNat ℚ) Cash.Proof.Kind.ge (f i x) 1 (h1 i x)
                    have q22 := Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℚ _ _ _ _ _ _ (@Cash.Proof.normNat ℚ _ 1) q15 (@Cash.Proof.aj ℚ _ _ _)) q21
                    have q23 := @Cash.Proof.cLeaf ℚ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normPowZero ℚ q4 2) q23
                    have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℚ q4 (|q2|)) q24 (@Cash.Proof.ajs ℚ _ _ _)
                    have q31 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℚ _ _ _ _ _ _ (@Cash.Proof.normAtom ℚ q4 (Nat.cast (f i x))) (@Cash.Proof.normNeg ℚ _ _ _ _ (@Cash.Proof.normZero ℚ _) (@Cash.Proof.azl ℚ _ _))
                      (@Cash.Proof.azr ℚ _ _)) (@Cash.Rules.natNonneg ℚ q4 (f i x))
                    have q35 := fun (q1 : ¬|q2| ≤ 2 ^ 0) => have q26 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 (Cash.Proof.negLE _ _ _ q1) :); have q29 := (fun (q20 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node
                      (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) q8)) => have q27 := (Cash.Proof.hadd _ _ _ _ _ q20 q26 (@Cash.Proof.both ℚ _ _ q8 _ _ _ _ _ (@Cash.Proof.ajs ℚ _ _ _) (@Cash.Proof.cLeaf ℚ _ _ _ _ rfl) (@Cash.Proof.azr ℚ _ _)) :);
                      have q28 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q22 q27 (@Cash.Proof.both ℚ _ _ _ _ _ _ _ _ q23 (@Cash.Proof.cLeaf ℚ _ q7 _ _ rfl) (@Cash.Proof.azl ℚ _ _)) :); (Cash.Proof.hfalse q28 :) :); have q34 := (fun
                      (q30 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) q8)) => have q32 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (@Cash.Proof.hadd ℚ _ _ _ _ _ _
                      (@Cash.Proof.hpos ℚ _ _ rfl) q30 (@Cash.Proof.right0 ℚ _ _ q8 _ _ _ (@Cash.Proof.aj ℚ _ _ _) (@Cash.Proof.aj ℚ _ _ q8))) q26 (@Cash.Proof.both ℚ _ _ q8 _ _ _ _ _ (@Cash.Proof.left0 ℚ _ _ _ _ _ _ q23
                      (@Cash.Proof.azl ℚ _ _)) (@Cash.Proof.cLeaf ℚ _ _ _ _ rfl) (@Cash.Proof.azr ℚ _ _)) :); have q33 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q31 q32 q14 :); (Cash.Proof.hfalse q33 :) :);
                      (Or.elim (Or.imp q12 q18 (And.right q19)) q29 q34 :)
                    exact Classical.byContradiction q35), f i x, by simp⟩, fun x => by rw [e, Nat.cast_prod]⟩


lemma norm_res (r : ℝ) : ‖res r‖ ≤ |r| := by
  exact QuotientAddGroup.norm_mk_le_norm

lemma dyadic (u : UnitAddCircle) (τ : ℕ) :
    ∃ q : ℚ, Small τ q ∧ ‖u - resQ q‖ ≤ err τ := by
  let r : ℝ := AddCircle.equivIco 1 0 u
  have h : res r = u := AddCircle.coe_equivIco
  have hr : 0 ≤ r ∧ r < 0 + 1 := (AddCircle.equivIco 1 0 u).property
  let z := ⌊r * 2^τ⌋
  have h₁ : 1 ≤ 2^τ := Nat.one_le_two_pow
  have hz : 0 ≤ z ∧ z ≤ 2^τ := by
    constructor
    · exact Int.floor_nonneg.mpr (by (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                      have q4 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                        (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left hr)
                                      have q7 := fun (q5 : @LT.lt ℝ _ 0 (2 ^ τ)) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                                        (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q5
                                      have q9 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                      have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 2) q9
                                      have q11 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                      have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q10 q11
                                      have q14 := fun (q8 : @LE.le ℝ _ 2 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 q8
                                      have q15 := And.left (And.right (@Cash.Rules.powFacts ℝ q3 2 τ))
                                      have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                      have q18 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q17
                                      have q19 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q21 := fun (q16 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.ge (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } Cash.Proof.eps)) =>
                                        have q20 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q16 q18 q19 :); (Cash.Proof.hfalse q20 :)
                                      have q22 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (2 ^ τ) 1 Cash.Proof.eps)
                                      have q23 := @FloorSemiring.instCharZero ℝ Real.instRing.toSemiring Real.partialOrder FloorRing.toFloorSemiring
                                      have q24 := @ZeroLEOneClass.factZeroLtOne _ _ _ _ Real.instZeroLEOneClass (@NeZero.charZero_one _ _ q23)
                                      have q25 := Cash.Proof.preL ((DFunLike.coe (AddCircle.equivIco 1 0) u).val) _ _ _ 1 q22
                                      have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 (@Eq.refl Bool true)
                                      have q27 := Cash.Proof.hmul _ _ _ _ _ q4 (Or.resolve_right (Or.imp q7 q14 q15) q21) q26
                                      have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ q3 (2 ^ τ)) q26
                                      have q29 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (DFunLike.coe (AddCircle.equivIco 1 0) u).val 1 (Cash.Proof.pre (2 ^ τ) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q30 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (DFunLike.coe (AddCircle.equivIco 1 0) u).val 1 (Cash.Proof.pre (2 ^ τ) 1 Cash.Proof.eps)))
                                      have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q28 q29) q30
                                      have q34 := fun (q1 : ¬0 ≤ r * 2 ^ τ) => have q32 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q31 (Cash.Proof.negLE _ _ _ q1) :);
                                        have q33 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q27 q32 q29 :); (Cash.Proof.hfalse q33 :)
                                      exact Classical.byContradiction q34))
    · exact_mod_cast (show (z:ℝ) ≤ 2^τ from by (set_option backward.isDefEq.respectTransparency false in
                                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                let q3 : ℝ := 2 ^ τ
                                                let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                have q5 := @FloorSemiring.instCharZero ℝ Real.instRing.toSemiring Real.partialOrder FloorRing.toFloorSemiring
                                                have q6 := @ZeroLEOneClass.factZeroLtOne _ _ _ _ Real.instZeroLEOneClass (@NeZero.charZero_one _ _ q5)
                                                let q7 := (DFunLike.coe (AddCircle.equivIco 1 0) u).val
                                                let q8 := Cash.Proof.pre q7 1 Cash.Proof.eps
                                                have q9 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q8)
                                                have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 (@Eq.refl Bool true)
                                                have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q7) (@Cash.Proof.normAtom ℝ q4 q3) q10
                                                let q12 := r * q3
                                                let q13 : ℝ := Cash.Proof.pre (Int.cast ⌊q12⌋) 1 Cash.Proof.eps
                                                have q14 := @Cash.Proof.cLeaf ℝ q4 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Int.cast ⌊q12⌋)) q14
                                                let q16 := Cash.Proof.pre q3 1 q8
                                                have q17 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
                                                have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q11 q15 q17) (And.left (Cash.Rules.realFloor q12))
                                                let q19 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                have q20 := @Cash.Proof.cLeaf ℝ q4 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) q20
                                                have q22 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) (Cash.Proof.leaf ⟨0, 1, 0⟩ q19)
                                                have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Int.cast ⌊q12⌋)) q21 q22
                                                have q27 := fun (q25 : @LT.lt ℝ _ 0 (2 ^ τ)) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                  (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q25
                                                have q29 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 2) q29
                                                have q31 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                                have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q30 q31
                                                have q34 := fun (q28 : @LE.le ℝ _ 2 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 q28
                                                have q35 := And.left (And.right (@Cash.Rules.powFacts ℝ q4 2 τ))
                                                have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                have q38 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q37
                                                have q39 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                have q41 := fun (q36 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.ge (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } Cash.Proof.eps)) =>
                                                  have q40 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q36 q38 q39 :); (Cash.Proof.hfalse q40 :)
                                                have q42 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                have q43 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.normOne ℝ q4) q42
                                                have q44 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q45 := @Cash.Proof.normNeg ℝ _ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) (@Cash.Proof.normAtom ℝ q4 q7) q44
                                                have q46 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
                                                have q47 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q43 q45 q46) (And.right hr)
                                                have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q19) rfl
                                                have q49 := @Cash.Proof.preL ℝ _ q3 Cash.Proof.eps q8 q8 1 (@Cash.Proof.epsL ℝ q4 q8)
                                                have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q49 (@Eq.refl Bool true)
                                                have q51 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
                                                have q52 := Cash.Proof.hmul _ _ _ _ _ (Or.resolve_right (Or.imp q27 q34 q35) q41) q47 (Cash.Proof.mulR _ _ _ _ _ _ q48 q50 q51)
                                                have q55 := fun (q1 : ¬Int.cast z ≤ q3) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q23 (Cash.Proof.negLE _ _ _ q1) :);
                                                  have q53 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q24 q52 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q19 _ _ (@Eq.refl Bool true))
                                                  (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q54 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q18 q53 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q13 _ _
                                                  (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q16 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q54 :)
                                                exact Classical.byContradiction q55))
  refine ⟨z / 2^τ, ⟨?_, z, by (set_option backward.isDefEq.respectTransparency false in
                               let q2 : ℚ := 2 ^ τ
                               let q3 := Int.cast z / q2 * q2
                               let q5 : (Cash.Proof.Setup ℚ) := { f := Rat.instField, o := Rat.linearOrder, h := Rat.instIsStrictOrderedRing }
                               let q6 := Cash.Proof.pre q2 1 Cash.Proof.eps
                               have q7 := @Cash.Proof.cLeaf ℚ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℚ q5 q2) q7
                               let q9 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                               have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℚ q5) q8 (@Cash.Proof.azl ℚ q5 q9)
                               have q12 := fun (q4 : q2 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q10 q4
                               let q14 := Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps
                               have q15 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℚ q5 q14)
                               have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                               have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℚ q5 q2) (@Cash.Proof.normAtom ℚ q5 (q2⁻¹)) q16
                               let q18 := Cash.Proof.pre q2 1 q14
                               have q19 := @Cash.Proof.cLeaf ℚ q5 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℚ q5) (Cash.Proof.normNeg _ _ _ q17 q19) (@Cash.Proof.aj ℚ _ _ _)
                               have q22 := fun (q13 : q2 * q2⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q20 q13
                               have q23 := And.right (And.right (@Cash.Rules.inv_rule ℚ q5 q2))
                               have q27 := fun (q25 : @LT.lt ℚ _ 0 (2 ^ τ)) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℚ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℚ q5 q2) (@Cash.Proof.normNeg ℚ _ _ _ _
                                 (@Cash.Proof.normZero ℚ q5) (@Cash.Proof.azl ℚ _ _)) (@Cash.Proof.azr ℚ _ _)) q25
                               have q29 := @Cash.Proof.cLeaf ℚ q5 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                               have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℚ q5 2) q29
                               have q31 := @Cash.Proof.azl ℚ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                               have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℚ q5) q30 q31
                               have q34 := fun (q28 : @LE.le ℚ _ 2 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 q28
                               have q35 := And.left (And.right (@Cash.Rules.powFacts ℚ q5 2 τ))
                               have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℚ q5 Cash.Proof.eps) rfl
                               have q38 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℚ q5 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℚ q5 (⟨2, 0, 0⟩) rfl) q37
                               have q39 := @Cash.Proof.cLeaf ℚ q5 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                               have q41 := fun (q36 : Cash.Proof.Holds (K := ℚ) Cash.Proof.Kind.ge (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } Cash.Proof.eps)) =>
                                 have q40 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q36 q38 q39 :); (Cash.Proof.hfalse q40 :)
                               have q42 := @Cash.Proof.cLeaf ℚ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q44 := fun (q24 : Cash.Proof.Holds Cash.Proof.Kind.eq q9) => have q43 := (Cash.Proof.hadd _ _ _ _ _ q24 (Or.resolve_right (Or.imp q27 q34 q35) q41) q42 :); (Cash.Proof.hfalse q43 :)
                               have q45 := Or.resolve_left (Or.imp q12 q22 (And.right (And.right q23))) q44
                               have q46 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                               let q47 : ℚ := Int.cast ⌊r * 2 ^ τ⌋
                               let q48 := Cash.Proof.pre q47 1 Cash.Proof.eps
                               have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℚ q5 q48) (@Eq.refl Bool true)
                               have q50 := @Cash.Proof.preR ℚ _ q47 q18 Cash.Proof.eps q18 1 (@Cash.Proof.epsR ℚ q5 q18)
                               have q51 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q50 (@Eq.refl Bool true)
                               let q52 := Cash.Proof.leaf ⟨1, 0, 0⟩ q48
                               let q53 := Cash.Proof.pre q47 1 q18
                               let q54 := Cash.Proof.leaf ⟨0, 1, 0⟩ q53
                               have q55 := Cash.Proof.mulL _ _ _ _ _ _ q49 q51 (@Cash.Proof.ajs ℚ q5 q52 q54)
                               have q57 := Cash.Proof.preL q47 _ _ _ 1 (@Cash.Proof.epsL ℚ q5 q14)
                               have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
                               have q59 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℚ q5 q47) (@Cash.Proof.normAtom ℚ q5 (q2⁻¹)) q58
                               have q60 := Eq.trans (@Cash.Rules.div_rule ℚ q5 (Int.cast z) q2) q59
                               have q61 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℚ q5 q14)
                               have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q47 _ _ _ 1 q61) (@Eq.refl Bool true)
                               have q63 := Cash.Proof.normMul _ _ _ _ _ q60 (@Cash.Proof.normAtom ℚ q5 q2) q62
                               have q64 := @Cash.Proof.cLeaf ℚ q5 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               let q65 := Cash.Proof.leaf ⟨1, 0, 0⟩ q53
                               have q66 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℚ q5 q47) (@Cash.Proof.normNeg ℚ _ q3 q65 q54 q63 q64) (@Cash.Proof.ajs ℚ q5 q52 q54)
                               have q67 := fun (q56 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 (Int.cast z)) => Cash.Proof.certify _ _ _ _ q66 q56
                               have q69 := @Cash.Proof.cLeaf ℚ q5 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               let q70 := Cash.Proof.leaf ⟨0, 1, 0⟩ q48
                               have q71 := @Cash.Proof.normNeg ℚ _ q47 q52 q70 (@Cash.Proof.normAtom ℚ q5 q47) q69
                               have q72 := Cash.Proof.normSub _ _ _ _ _ q63 q71 (@Cash.Proof.aj ℚ q5 q65 q70)
                               have q73 := fun (q68 : Cash.Proof.cmp Cash.Proof.Kind.gt (Int.cast z) q3) => Cash.Proof.certify _ _ _ _ q72 q68
                               let q75 := Cash.Proof.node q54 q52
                               have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℚ q5 q53) (@Eq.refl Bool true)
                               have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℚ q5 q48) (@Eq.refl Bool true)
                               have q78 := @Cash.Proof.mulL ℚ _ q54 q52 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q65 q70 (Cash.Proof.node q65 q70) q76 q77 (@Cash.Proof.aj ℚ q5 q65 q70)
                               have q79 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q45 q55) q78
                               have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℚ q5 q53) rfl
                               have q81 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℚ q5 q48) rfl
                               have q82 := @Cash.Proof.mulL ℚ _ q65 q70 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q54 q52 q75 q80 q81 (@Cash.Proof.aj ℚ q5 q54 q52)
                               have q83 := @Cash.Proof.heqMul ℚ _ (Cash.Proof.node q65 q70) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q75 q79 q82
                               have q84 := @Cash.Proof.cLeaf ℚ q5 q53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q85 := Cash.Proof.both _ _ _ _ _ _ _ q84 q69 (@Cash.Proof.azl ℚ q5 Cash.Proof.z)
                               have q87 := fun (q74 : Cash.Proof.Holds Cash.Proof.Kind.gt q75) => have q86 := (Cash.Proof.hadd _ _ _ _ _ q74 (Cash.Proof.heqMul _ _ _ q83 q78) q85 :); (Cash.Proof.hfalse q86 :)
                               have q90 := fun (q1 : ¬q3 = Int.cast z) => have q88 := (Or.resolve_left (Or.imp q67 q73 (Cash.Proof.neCases _ _ _ q1)) q87 :); have q89 := (Cash.Proof.hadd _ _ _ _ _
                                 (Cash.Proof.heqMul _ _ _ q45 q55) q88 q85 :); (Cash.Proof.hfalse q89 :)
                               exact Classical.byContradiction q90)⟩, ?_⟩
  · have h₂ : (1:ℚ) ≤ 2^τ := by exact_mod_cast h₁
    have h₃ : (z:ℚ) ≤ 2^τ := by exact_mod_cast hz.2
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : ℚ := 2 ^ τ
     let q3 := Int.cast z / q2
     let q4 := |q3|
     let q5 : (Cash.Proof.Setup ℚ) := { f := Rat.instField, o := Rat.linearOrder, h := Rat.instIsStrictOrderedRing }
     have q6 := @Cash.Proof.cLeaf ℚ q5 (Cash.Proof.pre (Int.cast z) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℚ q5 (Int.cast z)) q6
     have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℚ q5 q2) q7 (@Cash.Proof.ajs ℚ _ _ _)
     have q9 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.ge _ _ _ q8 h₃
     let q11 := q2⁻¹
     have q13 := fun (q10 : 0 < q11) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℚ _ q11 _ _ _ _ (@Cash.Proof.normAtom ℚ _ q11) (@Cash.Proof.normNeg ℚ _ _ _ _ (@Cash.Proof.normZero ℚ _) (@Cash.Proof.azl ℚ _ _))
       (@Cash.Proof.azr ℚ _ _)) q10
     let q15 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q16 := @Cash.Proof.cLeaf ℚ q5 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℚ q5 q2) q16
     let q18 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
     have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℚ q5) q17 (@Cash.Proof.azl ℚ q5 q18)
     have q21 := fun (q14 : q2 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 q14
     have q22 := And.right (And.right (@Cash.Rules.inv_rule ℚ q5 q2))
     have q26 := fun (q24 : @LT.lt ℚ _ 0 (2 ^ τ)) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℚ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℚ q5 q2) (@Cash.Proof.normNeg ℚ _ _ _ _ (@Cash.Proof.normZero ℚ q5)
       (@Cash.Proof.azl ℚ _ _)) (@Cash.Proof.azr ℚ _ _)) q24
     have q28 := @Cash.Proof.cLeaf ℚ q5 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℚ q5 2) q28
     have q30 := @Cash.Proof.azl ℚ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
     have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℚ q5) q29 q30
     have q33 := fun (q27 : @LE.le ℚ _ 2 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q31 q27
     have q34 := And.left (And.right (@Cash.Rules.powFacts ℚ q5 2 τ))
     have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℚ q5 Cash.Proof.eps) rfl
     have q37 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℚ q5 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℚ q5 (⟨2, 0, 0⟩) rfl) q36
     have q38 := @Cash.Proof.cLeaf ℚ q5 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q40 := fun (q35 : Cash.Proof.Holds (K := ℚ) Cash.Proof.Kind.ge (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } Cash.Proof.eps)) => have q39 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q35 q37 q38 :);
       (Cash.Proof.hfalse q39 :)
     have q41 := @Cash.Proof.cLeaf ℚ q5 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q43 := fun (q23 : Cash.Proof.Holds Cash.Proof.Kind.ge q18) => have q42 := (Cash.Proof.hadd _ _ _ _ _ q23 (Or.resolve_right (Or.imp q26 q33 q34) q40) q41 :); (Cash.Proof.hfalse q42 :)
     have q44 := Or.resolve_right (Or.imp q13 q21 (And.left q22)) q43
     let q45 := Cash.Proof.pre q11 1 Cash.Proof.eps
     have q46 := Cash.Proof.preL (Int.cast z) _ _ _ 1 (@Cash.Proof.epsL ℚ q5 q45)
     have q47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q46 rfl
     have q48 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℚ q5 q45)
     have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
     let q50 := Cash.Proof.pre (Int.cast z) 1 q45
     let q51 := Cash.Proof.leaf ⟨0, 1, 0⟩ q50
     let q52 := Cash.Proof.pre q2 1 q45
     have q53 := @Cash.Proof.ajs ℚ q5 q51 (Cash.Proof.leaf ⟨1, 0, 0⟩ q52)
     have q54 := Cash.Proof.hmul _ _ _ _ _ q9 q44 (Cash.Proof.mulL _ _ _ _ _ _ q47 q49 q53)
     have q57 := fun (q55 : q2 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q19 q55
     have q59 := @Cash.Proof.cLeaf ℚ q5 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q60 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℚ q5 q2) (@Cash.Proof.normAtom ℚ q5 q11) q49
     let q61 := Cash.Proof.leaf ⟨0, 1, 0⟩ q52
     have q62 := @Cash.Proof.aj ℚ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q61
     have q63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℚ q5) (Cash.Proof.normNeg _ _ _ q60 q59) q62
     have q65 := fun (q58 : q2 * q11 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q63 q58
     have q68 := fun (q66 : Cash.Proof.Holds Cash.Proof.Kind.eq q18) => Cash.Proof.hfalse (@Cash.Proof.hadd ℚ _ _ _ q18 _ _ q66 (Or.resolve_right (Or.imp q26 q33 q34) q40) q41)
     have q69 := Or.resolve_left (Or.imp q57 q65 (And.right (And.right q22))) q68
     let q71 := Cash.Proof.pre q4 1 Cash.Proof.eps
     let q72 := Cash.Proof.leaf ⟨1, 0, 0⟩ q71
     let q73 := Cash.Proof.node q72 q61
     have q74 := @Cash.Proof.aj ℚ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q73
     have q75 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℚ q5 q72 q61) q74
     have q76 := @Cash.Proof.aj ℚ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q73) q18
     have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
     let q80 := Cash.Proof.leaf ⟨1, 0, 0⟩ q50
     have q81 := @Cash.Proof.normMul ℚ _ (Int.cast z) q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Int.cast z) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q45) q80 (@Cash.Proof.normAtom ℚ q5 (Int.cast z))
       (@Cash.Proof.normAtom ℚ q5 q11) q79
     have q82 := Eq.trans (@Cash.Rules.div_rule ℚ q5 (Int.cast z) q2) q81
     have q83 := @Cash.Proof.cLeaf ℚ q5 q71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q84 := Cash.Proof.leaf ⟨0, 1, 0⟩ q71
     have q85 := @Cash.Proof.normNeg ℚ _ q4 q72 q84 (@Cash.Proof.normAtom ℚ q5 q4) q83
     have q86 := Cash.Proof.normSub _ _ _ _ _ q82 q85 (@Cash.Proof.ajs ℚ q5 q80 q84)
     have q88 := fun (q78 : |q3| = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q86 q78
     have q90 := @Cash.Proof.cLeaf ℚ q5 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q91 := @Cash.Proof.normSub ℚ _ (-q3) q4 q51 q84 (Cash.Proof.node q84 q51) (@Cash.Proof.normNeg ℚ _ q3 q80 q51 q82 q90) q85 (@Cash.Proof.ajs ℚ q5 q51 q84)
     have q93 := fun (q89 : |q3| = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q91 q89
     have q94 := And.right (And.right (@Cash.Rules.abs_rule ℚ q5 q3))
     have q96 := Eq.trans (@Cash.Rules.castIntNum ℚ q5 0) (@Cash.Proof.normNatZero ℚ q5)
     have q97 := Cash.Proof.normNeg _ _ _ q96 (@Cash.Proof.azl ℚ q5 Cash.Proof.z)
     have q98 := @Cash.Proof.azr ℚ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Int.cast z) 1 Cash.Proof.eps))
     have q99 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℚ q5 (Int.cast z)) q97 q98
     have q100 := @Cash.Proof.sendCmp ℚ q5 ℤ (Cash.embeddingInt ℚ) Cash.Proof.Kind.ge 0 z (And.left hz)
     have q101 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.certify _ _ _ _ q99 q100) q44 q79
     have q102 := @Cash.Proof.cLeaf ℚ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q103 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℚ q5) q102
     have q104 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℚ q5 q2) q103 (@Cash.Proof.ajs ℚ _ _ _)
     have q105 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q104 h₂
     have q106 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q101 q105 (@Cash.Proof.right1 ℚ _ _ _ q80 _ _ (@Cash.Proof.aj ℚ _ q80 _) (@Cash.Proof.aj ℚ _ _ _))
     have q108 := @Cash.Proof.cLeaf ℚ q5 q71 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q109 := @Cash.Proof.cLeaf ℚ q5 q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q110 := Cash.Proof.both _ _ _ _ _ _ _ q108 q109 (@Cash.Proof.azl ℚ q5 Cash.Proof.z)
     have q115 := @Cash.Proof.left0 ℚ _ q72 q61 q84 Cash.Proof.z q61 q83 (@Cash.Proof.azl ℚ q5 q61)
     have q116 := @Cash.Proof.both ℚ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q73 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q84 Cash.Proof.z q61 q61 q102 q115 (@Cash.Proof.azl ℚ q5 q61)
     have q117 := @Cash.Proof.right1 ℚ _ q80 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) q18 Cash.Proof.z q80 q41 (@Cash.Proof.azr ℚ q5 q80)
     have q118 := Cash.Proof.both _ _ _ _ _ _ _ q116 q117 (@Cash.Proof.aj ℚ q5 q61 q80)
     have q121 := fun (q1 : ¬q4 ≤ q2) => have q70 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℚ _ q4 q2 _ q18 _ (@Cash.Proof.normAtom ℚ _ q4) q17 (@Cash.Proof.aj ℚ _ _ q18)) (Cash.Proof.negLE _ _ _ q1) :);
       have q77 := (Cash.Proof.hadd _ _ _ _ _ q70 q69 (Cash.Proof.left0 _ _ _ _ _ q75 q76) :); have q107 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hadd ℚ _ _ _ _ _ _ (@Cash.Proof.hpos ℚ q5
       (⟨1, 0, 0⟩) rfl) q70 (@Cash.Proof.right0 ℚ _ q72 q18 _ _ _ (@Cash.Proof.aj ℚ _ _ q72) (@Cash.Proof.aj ℚ _ _ q18))) q106 (@Cash.Proof.both ℚ _ _ q18 _ _ q72 q80 _ (@Cash.Proof.left0 ℚ _ _ q72 _ _ q72 q102 (@Cash.Proof.azl ℚ _ q72))
       (@Cash.Proof.right1 ℚ _ q80 _ q18 _ q80 q41 (@Cash.Proof.azr ℚ _ q80)) (@Cash.Proof.aj ℚ _ q72 q80)) :); have q112 := (fun (q95 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q84 q51)) =>
       have q111 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q95 q107 q110 :); (Cash.Proof.hfalse q111 :) :); have q113 := (Or.resolve_right (Or.imp q88 q93 (And.right q94)) q112 :); have q114 := (Cash.Proof.hadd _ _ _ _ _ q113 q105
       (@Cash.Proof.both ℚ _ q84 q80 _ _ _ _ _ (@Cash.Proof.ajs ℚ _ q84 _) (@Cash.Proof.aj ℚ _ q80 _) (@Cash.Proof.aj ℚ _ _ _)) :); have q119 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q77 q114 q118 :);
       have q120 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q54 q119 (@Cash.Proof.both ℚ _ _ q51 q61 q80 _ _ _ q59 q109 (@Cash.Proof.azl ℚ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q120 :)
     exact Classical.byContradiction q121)
  change ‖u - res (Rat.cast _)‖ ≤ _
  rw [← h, ← map_sub]
  refine (norm_res _).trans ?_
  push_cast
  rw [← mul_div_cancel_right₀ r (by (set_option backward.isDefEq.respectTransparency false in
                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                     let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                     have q4 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (2 ^ τ) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (2 ^ τ)) q4
                                     have q6 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (2 ^ τ) 1 Cash.Proof.eps))
                                     have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q5 q6
                                     have q9 := @Cash.Proof.sendCmp ℝ q3 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 1 (2 ^ τ) h₁
                                     have q10 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 1) q10
                                     have q12 := Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.castNatPow ℝ _ _ τ) (@Cash.Proof.normAtom ℝ q3 (2 ^ τ))) q11 (@Cash.Proof.ajs ℝ _ _ _)
                                     have q13 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q12 q9) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q10 (@Cash.Proof.azl ℝ _ _))
                                     have q14 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (2 ^ τ) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q16 := fun (q1 : @Not (@Ne ℝ (2 ^ τ) 0)) => have q8 := (@Cash.Proof.certify _ q3 Cash.Proof.Kind.eq _ _ _ q7 (Classical.byContradiction q1) :);
                                       have q15 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q13 q14 :); (Cash.Proof.hfalse q15 :)
                                     exact Classical.byContradiction q16) : (2:ℝ)^τ ≠ 0), ← sub_div]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : ℝ := 2 ^ τ
   let q4 := (r * q3 - Int.cast z) / q3
   let q5 := |q4|
   let q7 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q9 := fun (q6 : 0 < q3⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ q3 q3 _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normAtom ℝ _ q3)
     (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q6
   let q11 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q12 := @Cash.Proof.cLeaf ℝ q7 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) q12
   let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
   have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q13 (@Cash.Proof.azl ℝ q7 q14)
   have q17 := fun (q10 : q3 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 q10
   have q18 := And.right (And.right (@Cash.Rules.inv_rule ℝ q7 q3))
   have q22 := fun (q20 : @LT.lt ℝ _ 0 (2 ^ τ)) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q7)
     (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q20
   have q24 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q7 2) q24
   have q26 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
   have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q25 q26
   have q29 := fun (q23 : @LE.le ℝ _ 2 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 q23
   have q30 := And.left (And.right (@Cash.Rules.powFacts ℝ q7 2 τ))
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q33 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q32
   have q34 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q36 := fun (q31 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.ge (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } Cash.Proof.eps)) => have q35 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q31 q33 q34 :);
     (Cash.Proof.hfalse q35 :)
   have q37 := @Cash.Proof.cLeaf ℝ q7 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q39 := fun (q19 : Cash.Proof.Holds Cash.Proof.Kind.ge q14) => have q38 := (Cash.Proof.hadd _ _ _ _ _ q19 (Or.resolve_right (Or.imp q22 q29 q30) q36) q37 :); (Cash.Proof.hfalse q38 :)
   have q40 := Or.resolve_right (Or.imp q9 q17 (And.left q18)) q39
   have q41 := @FloorSemiring.instCharZero ℝ Real.instRing.toSemiring Real.partialOrder FloorRing.toFloorSemiring
   have q42 := @ZeroLEOneClass.factZeroLtOne _ _ _ _ Real.instZeroLEOneClass (@NeZero.charZero_one _ _ q41)
   let q43 := (DFunLike.coe (AddCircle.equivIco 1 0) u).val
   let q44 := Cash.Proof.pre q43 1 Cash.Proof.eps
   have q45 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q44)
   have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 (@Eq.refl Bool true)
   have q47 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q43) (@Cash.Proof.normAtom ℝ q7 q3) q46
   let q48 := Cash.Proof.pre q3 1 q44
   have q49 := @Cash.Proof.cLeaf ℝ q7 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q50 := r * q3
   let q51 : ℝ := Int.cast ⌊q50⌋
   have q52 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q51) (@Cash.Proof.normOne ℝ q7) (@Cash.Proof.ajs ℝ _ _ _)
   let q53 := Cash.Proof.leaf ⟨0, 1, 0⟩ q48
   have q54 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q53
   let q55 := Cash.Proof.pre q51 1 Cash.Proof.eps
   let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
   have q57 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q53) q56
   have q58 := Cash.Proof.normSub _ _ _ _ _ q52 (Cash.Proof.normNeg _ _ _ q47 q49) (Cash.Proof.left0 _ _ _ _ _ q54 q57)
   have q59 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q58 (And.right (Cash.Rules.realFloor q50))
   let q60 := q3⁻¹
   let q61 := Cash.Proof.pre q60 1 Cash.Proof.eps
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q61) rfl
   have q63 := @Cash.Proof.preL ℝ _ q60 Cash.Proof.eps q44 q44 1 (@Cash.Proof.epsL ℝ q7 q44)
   let q64 := Cash.Proof.pre q60 1 q44
   have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preR ℝ _ q3 q61 q44 q64 1 q63) (@Eq.refl Bool true)
   have q66 := Cash.Proof.mulR _ _ _ _ _ _ q62 q65 (@Cash.Proof.ajs ℝ _ _ _)
   have q67 := @Cash.Proof.preL ℝ _ q60 Cash.Proof.eps q55 q55 1 (@Cash.Proof.epsL ℝ q7 q55)
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 (@Eq.refl Bool true)
   let q69 := Cash.Proof.pre q3 1 q64
   let q70 := Cash.Proof.leaf ⟨0, 1, 0⟩ q69
   let q71 := Cash.Proof.pre q60 1 q55
   let q72 := Cash.Proof.leaf ⟨1, 0, 0⟩ q71
   have q73 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q70 (Cash.Proof.leaf ⟨1, 0, 0⟩ q61)) q72
   have q74 := Cash.Proof.hmul _ _ _ _ _ q40 q59 (Cash.Proof.mulR _ _ _ _ _ _ q66 q68 q73)
   let q76 := |q4|
   have q77 := Cash.Proof.preR q60 _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q44)
   have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q3 q44 q61 q64 1 q77) (@Eq.refl Bool true)
   have q79 := @Cash.Proof.preR ℝ _ q60 q55 Cash.Proof.eps q55 1 (@Cash.Proof.epsR ℝ q7 q55)
   have q80 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q79 (@Eq.refl Bool true)
   let q81 := Cash.Proof.leaf ⟨1, 0, 0⟩ q69
   let q82 := Cash.Proof.leaf ⟨0, 1, 0⟩ q71
   have q83 := Cash.Proof.mulL _ _ _ _ _ _ q78 q80 (@Cash.Proof.aj ℝ q7 q81 q82)
   have q84 := @Cash.Proof.cLeaf ℝ q7 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q85 := Cash.Proof.leaf ⟨0, 1, 0⟩ q55
   have q86 := @Cash.Proof.normNeg ℝ _ q51 q56 q85 (@Cash.Proof.normAtom ℝ q7 q51) q84
   have q87 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q48) q85
   have q88 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) (@Cash.Proof.normAtom ℝ q7 q3) (@Cash.Proof.normAtom ℝ q7 q60)
   have q89 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q47 q86 q87) q88 q83
   let q90 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q91 := @Cash.Proof.cLeaf ℝ q7 q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q92 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q91
   let q93 := Cash.Proof.leaf ⟨0, 1, 0⟩ q90
   have q94 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q81 q93) q82
   have q95 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q81 q93) q94
   have q96 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ q3) q89) q92 q95
   have q98 := fun (q75 : q76 = q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q96 q75
   have q100 := @Cash.Proof.cLeaf ℝ q7 q69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q101 := @Cash.Proof.cLeaf ℝ q7 q71 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q102 := @Cash.Proof.both ℝ _ q81 q82 q70 q72 Cash.Proof.z Cash.Proof.z Cash.Proof.z q100 q101 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q103 := @Cash.Proof.normNeg ℝ _ q4 (Cash.Proof.node q81 q82) (Cash.Proof.node q70 q72) (Eq.trans (@Cash.Rules.div_rule ℝ _ _ q3) q89) q102
   let q104 := Cash.Proof.node q70 q93
   have q105 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q70 q93) (@Cash.Proof.aj ℝ q7 q104 q72)
   have q107 := fun (q99 : q76 = -q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q103 q92 q105) q99
   have q108 := And.right (And.right (@Cash.Rules.abs_rule ℝ q7 q4))
   have q110 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q50 q51 _ q85 _ q47 q86 q87) (And.left (Cash.Rules.realFloor q50))
   have q111 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q110 q40 q83) q40 (@Cash.Proof.left0 ℝ _ q81 q82 _ _ _ (@Cash.Proof.aj ℝ _ q81 _) (@Cash.Proof.aj ℝ _ _ q82))
   have q112 := @Cash.Proof.cLeaf ℝ q7 q61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q113 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q60) q112
   let q114 := Cash.Proof.leaf ⟨1, 0, 0⟩ q90
   let q115 := Cash.Proof.leaf ⟨0, 1, 0⟩ q61
   have q116 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q113 (@Cash.Proof.aj ℝ q7 q114 q115)
   have q122 := @Cash.Proof.cLeaf ℝ q7 q90 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q123 := @Cash.Proof.left1 ℝ _ q81 q93 q114 Cash.Proof.z q81 q122 (@Cash.Proof.azr ℝ q7 q81)
   have q124 := @Cash.Proof.right0 ℝ _ q114 q115 (Cash.Proof.node q81 q93) q81 (Cash.Proof.node q81 q115) q123 (@Cash.Proof.aj ℝ q7 q81 q115)
   have q125 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q81 q115) q82
   have q128 := fun (q1 : ¬q5 ≤ err τ) => have q117 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q116 (Cash.Proof.negLE _ _ _ q1) :); have q118 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q111 q117 (@Cash.Proof.left0 ℝ _ _ q82 _ _ _
     (@Cash.Proof.both ℝ _ q81 _ q114 q115 _ _ _ (@Cash.Proof.aj ℝ _ q81 q114) q112 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ q82)) :); have q120 := (fun (q109 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q104 q72)) =>
     have q119 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q109 q118 (@Cash.Proof.both ℝ _ q104 q72 _ q82 _ _ _ (@Cash.Proof.both ℝ _ q70 q93 q81 q114 _ _ _ (@Cash.Proof.cLeaf ℝ _ q69 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.cLeaf ℝ _ q90 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q71 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q119 :) :);
     have q121 := (Or.resolve_right (Or.imp q98 q107 (And.right q108)) q120 :); have q126 := (Cash.Proof.hadd _ _ _ _ _ q121 q117 (Cash.Proof.left0 _ _ _ _ _ q124 q125) :);
     have q127 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q74 q126 (@Cash.Proof.both ℝ _ _ q72 _ q82 _ _ _ (@Cash.Proof.both ℝ _ q70 _ q81 q115 _ _ _ (@Cash.Proof.cLeaf ℝ _ q69 _ _ (@Eq.refl Bool true)) q112
     (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q71 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q127 :)
   exact Classical.byContradiction q128)


lemma Box.pull {Y} {L : Layout V X} {g : X → ℕ} (h : Box L g)
    {M : Layout V Y} {f : Y → X} (hf : M.Local L f) :
    Box M (fun y => g (f y)) :=
  ⟨h.1.pull hf, fun _ => h.2 _⟩

namespace Pattern

def word (P : Pattern V) (n) : (Fin n → P.Y) → ℕ := tpow P.pat n

lemma word_le (P : Pattern V) (n y) : P.word n y ≤ 1 := by
  rw [word, tpow_apply]
  exact Finset.prod_le_one' (fun _ _ => P.bit _)

lemma rat_eq (P : Pattern V) (n y) : P.rat n y = ↑(P.word n y) := by
  simp [rat, word]

end Pattern


namespace Tune

variable [Fintype V] [Nonempty V] (P : Tune V)

lemma serves_pattern {L : Layout V X} {n} {g}
    (h : Box (L.prod (P.L.pow n)) g) (z : UnitAddCircle) (τ) :
    P.Serves L (fun x => ∑ y, (g (x,y) * P.word n y) • z) τ (P.m*n) := by
  obtain ⟨q,hq,e⟩ := dyadic z (τ+P.C*n)
  refine .inr ⟨n,le_rfl, _, ((Pure.const _ hq).mul h.small).mix.mono le_rfl
    (Nat.zero_le _), fun x => ?_⟩
  rw [map_sum, ← Finset.sum_sub_distrib]
  apply err_sum (d := P.C*n)
  · intro y
    rw [Pattern.rat_eq, mul_assoc, ← Nat.cast_mul, mul_comm q, ← nsmul_eq_mul,
      map_nsmul, ← smul_sub]
    have h' : g (x,y) * P.word n y ≤ 1 := by (set_option backward.isDefEq.respectTransparency false in
                                              let qq2 := g (x, y)
                                              let qq3 := Pattern.word P.toPattern n y
                                              let qq4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                              have qq5 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ qq4 qq2)
                                              have qq6 := @Cash.Proof.sendCmp ℝ qq4 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge qq3 1 (@Pattern.word_le V P.toPattern n y)
                                              let qq7 : ℝ := Nat.cast qq3
                                              let qq8 := Cash.Proof.pre qq7 1 Cash.Proof.eps
                                              have qq9 := @Cash.Proof.cLeaf ℝ qq4 qq8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have qq10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq7) qq9
                                              have qq11 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq8)
                                              have qq12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ qq4 1) qq10 qq11
                                              let qq13 : ℝ := Nat.cast qq2
                                              let qq14 := Cash.Proof.pre qq13 1 Cash.Proof.eps
                                              have qq15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq14) rfl
                                              have qq16 := @Cash.Proof.preL ℝ _ qq13 Cash.Proof.eps qq8 qq8 1 (@Cash.Proof.epsL ℝ qq4 qq8)
                                              have qq17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq16 (@Eq.refl Bool true)
                                              let qq18 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq14
                                              let qq19 := Cash.Proof.pre qq13 1 qq8
                                              have qq20 := @Cash.Proof.ajs ℝ qq4 qq18 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq19)
                                              have qq21 := Cash.Proof.hmul _ _ _ _ _ qq5 (Cash.Proof.certify _ _ _ _ qq12 qq6) (Cash.Proof.mulR _ _ _ _ _ _ qq15 qq17 qq20)
                                              have qq22 := @Cash.Proof.aLeaf ℝ qq4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                              have qq23 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNat ℝ qq4 1) (@Cash.Proof.normOne ℝ qq4) qq22
                                              have qq24 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                              have qq25 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 1) Cash.Proof.eps) _ _ qq23 qq24
                                              have qq26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq16 rfl
                                              let qq27 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq19
                                              have qq28 := @Cash.Proof.normMul ℝ _ qq13 qq7 qq18 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq8) qq27 (@Cash.Proof.normAtom ℝ qq4 qq13) (@Cash.Proof.normAtom ℝ qq4 qq7) qq26
                                              have qq29 := Eq.trans (@Cash.Rules.castNatMul ℝ qq4 qq2 qq3) qq28
                                              have qq30 := @Cash.Proof.ajs ℝ qq4 qq27 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                              have qq32 := @Cash.Proof.sendCmp ℝ qq4 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge qq2 1 (@And.right _ _ h _)
                                              have qq33 := @Cash.Proof.cLeaf ℝ qq4 qq14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have qq34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq13) qq33
                                              let qq35 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq14
                                              have qq36 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq35
                                              have qq37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ qq4 1) qq34 qq36
                                              have qq38 := @Cash.Proof.aLeaf ℝ qq4 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have qq39 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node qq27 qq35)
                                              have qq40 := Cash.Proof.both _ _ _ _ _ _ _ qq38 (@Cash.Proof.aj ℝ qq4 qq27 qq35) qq39
                                              have qq44 := fun (qq1 : ¬qq2 * qq3 ≤ 1) => have qq31 := (Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq29 qq25 qq30) (@Cash.Proof.sendGap ℝ _ ℕ _ _ _ (@Eq.refl Bool true)
                                                (@Cash.Proof.negLE ℕ _ _ _ qq1)) :); have qq41 := (Cash.Proof.hadd _ _ _ _ _ qq31 (Cash.Proof.certify _ _ _ _ qq37 qq32) qq40 :); have qq42 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _
                                                (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 0⟩) rfl) qq41 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :);
                                                have qq43 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq21 qq42 (@Cash.Proof.both ℝ _ _ qq18 qq27 qq35 _ _ _ (@Cash.Proof.cLeaf ℝ _ qq19 _ _ (@Eq.refl Bool true)) qq33
                                                (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse qq43 :)
                                              exact Classical.byContradiction qq44)
    rcases Nat.eq_zero_or_pos (g (x,y) * P.word n y) with hz|hz
    · simpa [hz] using (err_pos _).le
    · simpa [show g (x,y) * P.word n y = 1 by omega] using e
  rw [pow_mul, Fintype.card_fun, Fintype.card_fin]
  apply Nat.pow_le_pow_left
  exact (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) (le_max_right ..))


lemma serves_box {L : Layout V X} {g} (h : Box L g) (z : UnitAddCircle) (τ) :
    P.Serves L (fun x => g x • z) τ 0 := by
  have hf : (L.prod (P.L.pow 0)).Local L Prod.fst := fun _ _ _ e => e.1
  simpa [Pattern.word] using P.serves_pattern (h.pull hf) z τ

end Tune
end OAI.NumberTheory.RankCircuits.PF
