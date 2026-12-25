-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.PF.Pattern
public import OAI.NumberTheory.RankCircuits.QPrice.Nonarch
public import OAI.NumberTheory.RankCircuits.MNP

/-! Calibrating visible wire distances. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}

open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

lemma wire_nz (K : Type) [Field K] : wire Bool K ≠ 0 :=
  Function.ne_iff.mpr ⟨(true,true), by simp [wire]⟩

def cable (K : Type) [Field K] (a b : S) : Stock (Goods S K) :=
  (log 2)⁻¹ • lot (pack (Layout.wire a b Bool) (wire_nz K))

def net (K : Type) [Field K] [Fintype V] (i : V → S)
    (y : V × V → ℝ) : Stock (Goods S K) :=
  ∑ e, y e • cable K (i e.1) (i e.2)

variable [Fintype V]

lemma net_nn (K : Type) [Field K] (i : V → S) {y} (h : 0 ≤ y) :
    0 ≤ net K i y :=
  Finset.sum_nonneg (fun e _ =>
    smul_nonneg (h e) (smul_nonneg (inv_nonneg.mpr log2pos.le) (lot_nn _)))

section

variable {v : AbsoluteValue K ℝ} {na k} (p : QPrice S v na k)

lemma value_cable (a b) : bill (value p) (cable K a b) = p.dist a b := by
  rw [cable,map_smul,bill_lot,value_pack,QPrice.real,p.val_wire]
  simp only [WithBot.unbotD_coe,Nat.card_eq_fintype_card,Fintype.card_bool,Nat.cast_ofNat,
    smul_eq_mul]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := QPrice.dist p a b
   let q4 := (log 2)⁻¹ * (q3 * log 2)
   let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q7 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log 2)) q7
   have q9 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))
   have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q8 q9
   have q12 := fun (q5 : log 2 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q10 q5
   have q14 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (log 2)) (@Cash.Proof.normAtom ℝ q6 (log 2)) (@Cash.Proof.normAtom ℝ q6 ((log 2)⁻¹))
   have q15 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps)
   have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (log 2) _ _ _ 1 q15) rfl
   have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (log 2)) q14 q16
   have q18 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log 2) 1 (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) (Cash.Proof.normNeg _ _ _ q17 q18) (@Cash.Proof.aj ℝ _ _ _)
   have q21 := fun (q13 : log 2 * (log 2)⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q19 q13
   have q22 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 (log 2)))
   have q24 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (log 2)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ _ _))
     (@Cash.Proof.azr ℝ _ _)) log2pos
   have q25 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q27 := fun (q23 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q23 q24 q25)
   have q28 := Or.resolve_left (Or.imp q12 q21 (And.right (And.right q22))) q27
   let q29 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q29) rfl
   have q31 := Cash.Proof.preL ((log 2)⁻¹) _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q29)
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (log 2) _ _ _ 1 q31) (@Eq.refl Bool true)
   let q33 := Cash.Proof.pre (log 2) 1 (Cash.Proof.pre (log 2)⁻¹ 1 q29)
   let q34 := Cash.Proof.leaf ⟨0, 1, 0⟩ q33
   have q35 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q29) q34
   have q36 := Cash.Proof.heqMul _ _ _ q28 (Cash.Proof.mulL _ _ _ _ _ _ q30 q32 q35)
   have q38 := Cash.Proof.preR (log 2) _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q29)
   have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
   have q40 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normAtom ℝ q6 (log 2)) q39
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (log 2) _ _ _ 1 q31) (@Eq.refl Bool true)
   have q42 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 ((log 2)⁻¹)) q40 q41
   have q43 := @Cash.Proof.cLeaf ℝ q6 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q44 := Cash.Proof.leaf ⟨1, 0, 0⟩ q33
   have q45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normNeg ℝ _ q4 q44 q34 q42 q43) q35
   have q46 := fun (q37 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q3) => Cash.Proof.certify _ _ _ _ q45 q37
   have q48 := @Cash.Proof.cLeaf ℝ q6 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q49 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q48
   have q50 := @Cash.Proof.ajs ℝ q6 q44 (Cash.Proof.leaf ⟨0, 1, 0⟩ q29)
   have q52 := fun (q47 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q4) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q42 q49 q50) q47
   have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q29) rfl
   have q55 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q33) (@Eq.refl Bool true)
   have q56 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q29) q44
   have q57 := Cash.Proof.heqMul _ _ _ q36 (Cash.Proof.mulL _ _ _ _ _ _ q54 q55 q56)
   have q59 := fun (q53 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q29) q34)) => have q58 := (Cash.Proof.hadd _ _ _ _ _ q53 q57 (@Cash.Proof.both ℝ _ _ q34 _ q44 _ _ _ q48
     (@Cash.Proof.cLeaf ℝ _ q33 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q58 :)
   have q62 := fun (q1 : ¬q4 = q3) => have q60 := (Or.resolve_left (Or.imp q46 q52 (Cash.Proof.neCases _ _ _ q1)) q59 :); have q61 := (Cash.Proof.hadd _ _ _ _ _ q36 q60 (@Cash.Proof.both ℝ _ _ q34 _ q44 _ _ _ q48
     (@Cash.Proof.cLeaf ℝ _ q33 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q61 :)
   exact Classical.byContradiction q62)


lemma value_net (i : V → S) (y) :
    bill (value p) (net K i y) = ∑ e, y e * p.dist (i e.1) (i e.2) := by
  simp [net,value_cable]

end

structure Calibrated (P : Market V S) (d : V → V → ℝ) (δ : ℝ) : Prop where
  upper (y) (lo : 0 ≤ y) (hi : ∀ e, y e ≤ 2) :
    P.cold.Q (net ℂ P.inc y) ≤ (∑ e, y e * d e.1 e.2) + δ
  lower :
    (∑ e : V × V, d e.1 e.2) - δ ≤ P.cold.Q (net ℂ P.inc 1)

open Filter

set_option maxHeartbeats 4000000 in
private lemma degrees {I : Type} [Fintype I] {d : I → ℝ} (h : ∀ e, 0 ≤ d e)
    (hs : 0 < ∑ e, d e) {η : ℝ} (hη : 0 < η) (b : ℝ) :
    ∃ (n : ℕ) (m : ℝ) (k : I → ℕ), 0 < n ∧ 0 < m ∧ m = n * log 2 * ∑ e, d e ∧
      ∀ e, 0 < k e ∧ d e * (k e * log 2) ≤ m - b ∧ m ≤ (d e + η) * (k e * log 2) := by
  let f (n : ℕ) := n * log 2 * ∑ e, d e
  have tf : Tendsto f atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const log2pos).atTop_mul_const hs
  let k n e := ⌈f n / ((d e + η)*log 2)⌉₊

  have ev : ∀ᶠ n in atTop, ∀ e, b + d e * log 2 ≤
      f n / ((d e + η)*log 2) * (η * log 2) := by
    refine eventually_all.mpr (fun e => ?_)
    exact ((tf.atTop_div_const (by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                    have q4 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
                                    have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL η _ _ _ 1 q4) rfl
                                    have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d e) _ _ _ 1 q4) rfl
                                    have q7 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre η 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d e) 1 (Cash.Proof.pre
                                      (log 2) 1 Cash.Proof.eps)))
                                    have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ η _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ η) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q3 (log 2))
                                      (Cash.Proof.mulL _ _ _ _ _ _ q5 q6 q7)
                                    have q9 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre η 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q10 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (d e) 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q11 := Cash.Proof.both _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q8 q11) (@Cash.Proof.azl ℝ _ _)
                                    have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    have q15 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre η 1 Cash.Proof.eps))
                                    have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 η) q14 q15
                                    have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 hη
                                    have q18 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d e) 1 Cash.Proof.eps))
                                    have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (d e)) q14 q18
                                    have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 (h e)
                                    have q21 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre η 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d e) 1 Cash.Proof.eps))
                                    have q22 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (log 2)) q14 (@Cash.Proof.azr ℝ _ _)) log2pos
                                    have q23 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hadd _ _ _ _ _ q17 q20 q21) q22 (Cash.Proof.mulL _ _ _ _ _ _ q5 q6 q7)
                                    have q25 := fun (q1 : ¬0 < (d e + η) * log 2) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (Cash.Proof.negLT _ _ _ q1) :);
                                      have q24 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q13 q23 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                      (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q24 :)
                                    exact Classical.byContradiction q25))).atTop_mul_const (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                                have q4 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
                                                                                                have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL η _ _ _ 1 q4) rfl
                                                                                                have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 η) (@Cash.Proof.normAtom ℝ q3 (log 2)) q5
                                                                                                have q7 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre η 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q6 q7) (@Cash.Proof.azl ℝ _ _)
                                                                                                have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                                have q11 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre η 1 Cash.Proof.eps))
                                                                                                have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 η) q10 q11
                                                                                                have q13 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 hη
                                                                                                have q14 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (log 2)) q10
                                                                                                  (@Cash.Proof.azr ℝ _ _)) log2pos
                                                                                                have q15 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre η 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                have q17 := fun (q1 : ¬0 < η * log 2) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 (Cash.Proof.negLT _ _ _ q1) :);
                                                                                                  have q16 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q9 (Cash.Proof.hmul _ _ _ _ _ q13 q14 q5) q15 :); (Cash.Proof.hfalse q16 :)
                                                                                                exact Classical.byContradiction q17))).eventually
      (eventually_ge_atTop _)
  obtain ⟨n,hlo,hn,hf⟩ := (ev.and ((eventually_gt_atTop 0).and
    (tf.eventually (eventually_gt_atTop 0)))).exists
  refine ⟨n,f n,k n,hn,hf,rfl, fun e => ?_⟩
  have eq := div_mul_cancel₀ (f n) (show (d e + η)*log 2 ≠ 0 by (set_option backward.isDefEq.respectTransparency false in
                                                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                 let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                 have q4 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
                                                                 have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL η _ _ _ 1 q4) rfl
                                                                 have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d e) _ _ _ 1 q4) rfl
                                                                 have q7 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre η 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d e) 1
                                                                   (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)))
                                                                 have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ η _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ η) (@Cash.Proof.ajs ℝ _ _ _))
                                                                   (@Cash.Proof.normAtom ℝ q3 (log 2)) (Cash.Proof.mulL _ _ _ _ _ _ q5 q6 q7)
                                                                 have q9 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre η 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have q10 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (d e) 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have q11 := Cash.Proof.both _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                 have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q8 q11) (@Cash.Proof.azl ℝ _ _)
                                                                 have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                 have q15 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre η 1 Cash.Proof.eps))
                                                                 have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 η) q14 q15
                                                                 have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 hη
                                                                 have q18 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d e) 1 Cash.Proof.eps))
                                                                 have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (d e)) q14 q18
                                                                 have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 (h e)
                                                                 have q21 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre η 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d e) 1 Cash.Proof.eps))
                                                                 have q22 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (log 2)) q14 (@Cash.Proof.azr ℝ _ _)) log2pos
                                                                 have q23 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hadd _ _ _ _ _ q17 q20 q21) q22 (Cash.Proof.mulL _ _ _ _ _ _ q5 q6 q7)
                                                                 have q25 := fun (q1 : ¬(d e + η) * log 2 ≠ 0) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q12 (@Classical.byContradiction _ q1) :);
                                                                   have q24 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q13 q23 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                                   (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q24 :)
                                                                 exact Classical.byContradiction q25))
  dsimp only [k]
  refine ⟨Nat.ceil_pos.mpr (by (set_option backward.isDefEq.respectTransparency false in
                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                let q3 := (d e + η) * log 2
                                let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                let q5 := Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps
                                have q6 := Cash.Proof.preL (f n) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q5)
                                have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 (@Eq.refl Bool true)
                                have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (f n)) (@Cash.Proof.normAtom ℝ q4 (q3⁻¹)) q7
                                have q9 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (f n) 1 q5) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q10 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 (f n) q3) q8) q9
                                have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q10 (@Cash.Proof.azl ℝ _ _)
                                have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                have q14 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre η 1 Cash.Proof.eps))
                                have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 η) q13 q14
                                have q16 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q15 hη
                                have q17 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d e) 1 Cash.Proof.eps))
                                have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (d e)) q13 q17
                                have q19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 (h e)
                                have q20 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre η 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d e) 1 Cash.Proof.eps))
                                have q21 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
                                have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL η _ _ _ 1 q21) rfl
                                have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d e) _ _ _ 1 q21) rfl
                                have q24 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre η 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d e) 1 (Cash.Proof.pre
                                  (log 2) 1 Cash.Proof.eps)))
                                have q25 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q13 (@Cash.Proof.azr ℝ _ _)) log2pos
                                have q26 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hadd _ _ _ _ _ q16 q19 q20) q25 (Cash.Proof.mulL _ _ _ _ _ _ q22 q23 q24)
                                have q27 := @Cash.Proof.preR ℝ _ (log 2) q5 Cash.Proof.eps q5 1 (@Cash.Proof.epsR ℝ q4 q5)
                                let q28 := Cash.Proof.pre (log 2) 1 q5
                                have q29 := @Cash.Proof.preR ℝ _ (d e) q5 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) q28 1 q27
                                have q30 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (f n) _ _ _ 1 q29) rfl
                                have q31 := Cash.Proof.preL (f n) _ _ _ 1 (Cash.Proof.preR η _ _ _ 1 q27)
                                have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q31 (@Eq.refl Bool true)
                                let q33 := Cash.Proof.pre (f n) 1 (Cash.Proof.pre (d e) 1 q28)
                                let q34 := Cash.Proof.leaf ⟨0, 1, 0⟩ q33
                                let q35 := Cash.Proof.pre (f n) 1 (Cash.Proof.pre η 1 q28)
                                let q36 := Cash.Proof.leaf ⟨0, 1, 0⟩ q35
                                have q37 := Cash.Proof.mulR _ _ _ _ _ _ q30 q32 (@Cash.Proof.ajs ℝ q4 q34 q36)
                                have q39 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ η _ _ _ (@Cash.Proof.normAtom ℝ q4 (d e)) (@Cash.Proof.normAtom ℝ q4 η) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q4 (log 2))
                                  (Cash.Proof.mulL _ _ _ _ _ _ q22 q23 q24)
                                have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (f n) _ _ _ 1 q29) rfl
                                have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
                                let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q33
                                let q43 := Cash.Proof.leaf ⟨1, 0, 0⟩ q35
                                have q44 := Cash.Proof.mulR _ _ _ _ _ _ q40 q41 (@Cash.Proof.ajs ℝ q4 q42 q43)
                                have q45 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 (f n) q3) q8) q39 q44
                                have q46 := @Cash.Proof.cLeaf ℝ q4 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q47 := @Cash.Proof.cLeaf ℝ q4 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q48 := @Cash.Proof.both ℝ _ q43 q42 q36 q34 Cash.Proof.z Cash.Proof.z Cash.Proof.z q46 q47 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                have q49 := @Cash.Proof.normNeg ℝ _ (f n / q3 * q3) (Cash.Proof.node q43 q42) (Cash.Proof.node q36 q34) q45 q48
                                have q50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (f n)) q49 (@Cash.Proof.right1 ℝ _ q36 q34 _ _ _ (@Cash.Proof.ajs ℝ _ _ q34) (@Cash.Proof.aj ℝ _ q36 _))
                                have q51 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q50 eq
                                have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q35) (@Eq.refl Bool true)
                                have q53 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q33) (@Eq.refl Bool true)
                                let q54 := Cash.Proof.pre (f n) 1 Cash.Proof.eps
                                have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q54) rfl
                                let q56 := Cash.Proof.leaf ⟨0, 1, 0⟩ q54
                                let q57 := Cash.Proof.node q42 q56
                                have q58 := @Cash.Proof.mulL ℝ _ q34 (Cash.Proof.leaf ⟨1, 0, 0⟩ q54) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q42 q56 q57 q53 q55 (@Cash.Proof.aj ℝ q4 q42 q56)
                                have q59 := Cash.Proof.mulL _ _ _ _ _ _ q52 q58 (@Cash.Proof.aj ℝ q4 q43 q57)
                                have q60 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q54)
                                have q61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (f n)) q13 q60
                                have q62 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q61 hf
                                have q63 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q51 q59) q62 (@Cash.Proof.left1 ℝ _ q43 q57 _ q42 _ (@Cash.Proof.left1 ℝ _ q42 q56 _ _ q42 (@Cash.Proof.cLeaf ℝ _ q54 _ _ (@Eq.refl Bool true))
                                  (@Cash.Proof.azr ℝ _ q42)) (@Cash.Proof.aj ℝ _ q43 q42))
                                have q64 := @Cash.Proof.cLeaf ℝ q4 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q65 := @Cash.Proof.cLeaf ℝ q4 q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q66 := Cash.Proof.both _ _ _ _ _ _ _ q64 q65 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                have q68 := fun (q1 : ¬0 < f n / q3) => have q12 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 (@Cash.Proof.negLT ℝ _ _ _ q1) :); have q38 := (Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q12 q26 q37 :);
                                  have q67 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q38 q63 q66 :); (Cash.Proof.hfalse q67 :)
                                exact Classical.byContradiction q68)), ?_, ?_⟩
  · (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := (d e + η) * log 2
     let q4 := f n / q3
     let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q7 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d e) 1 Cash.Proof.eps))
     have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (d e)) q6 q7
     have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 (h e)
     have q10 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q6 (@Cash.Proof.azr ℝ _ _)) log2pos
     have q11 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
     have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d e) _ _ _ 1 q11) rfl
     let q13 := q3⁻¹
     let q14 := Cash.Proof.pre q13 1 Cash.Proof.eps
     have q15 := Cash.Proof.preL (f n) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q14)
     have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 (@Eq.refl Bool true)
     have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (f n)) (@Cash.Proof.normAtom ℝ q5 q13) q16
     have q18 := Eq.trans (@Cash.Rules.div_rule ℝ q5 (f n) q3) q17
     have q19 := Cash.Proof.normAdd _ _ _ _ _ q18 (@Cash.Proof.normOne ℝ q5) (@Cash.Proof.ajs ℝ _ _ _)
     let q20 : ℝ := Int.cast ⌈q4⌉
     let q21 := Cash.Proof.pre q20 1 Cash.Proof.eps
     have q22 := @Cash.Proof.cLeaf ℝ q5 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q20) q22
     let q24 := Cash.Proof.pre (f n) 1 q14
     let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
     let q26 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
     have q27 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q26 q25)
     have q28 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q25 q26) q27
     have q29 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q19 q23 q28) (And.right (Cash.Rules.realCeil q4))
     have q30 := @Cash.Proof.preL ℝ _ (log 2) Cash.Proof.eps q21 q21 1 (@Cash.Proof.epsL ℝ q5 q21)
     let q31 := Cash.Proof.pre (log 2) 1 q21
     have q32 := @Cash.Proof.preL ℝ _ (d e) (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) q21 q31 1 q30
     have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q32 (@Eq.refl Bool true)
     have q34 := Cash.Proof.preL (log 2) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q14)
     let q35 := Cash.Proof.pre (log 2) 1 q14
     have q36 := @Cash.Proof.preL ℝ _ (d e) (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) q14 q35 1 q34
     have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (f n) _ _ _ 1 q36) (@Eq.refl Bool true)
     have q38 := Cash.Proof.mulR _ _ _ _ _ _ q33 q37 (@Cash.Proof.aj ℝ _ _ _)
     let q39 := Cash.Proof.pre (d e) 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
     have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q39) (@Eq.refl Bool true)
     let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
     let q42 := Cash.Proof.pre (d e) 1 q31
     let q43 := Cash.Proof.pre (f n) 1 (Cash.Proof.pre (d e) 1 q35)
     have q44 := @Cash.Proof.ajs ℝ q5 q41 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q42) (Cash.Proof.leaf ⟨1, 0, 0⟩ q43))
     have q45 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q9 q10 q12) q29 (Cash.Proof.mulR _ _ _ _ _ _ q40 q38 q44)
     have q46 := Eq.trans (Cash.Rules.realNCeil q4) (@Eq.trans ℝ _ _ _ (@Cash.Rules.castIntToNat ℝ _ _) (@Cash.Proof.normAtom ℝ _ _))
     let q47 := max q20 0
     have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q47 _ _ _ 1 q11) (@Eq.refl Bool true)
     have q49 := Cash.Proof.normMul _ _ _ _ _ q46 (@Cash.Proof.normAtom ℝ q5 (log 2)) q48
     let q50 := Cash.Proof.pre q47 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
     have q51 := Cash.Proof.preL (d e) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q50)
     have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 (@Eq.refl Bool true)
     have q53 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (d e)) q49 q52
     have q54 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q55 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (f n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q56 := Cash.Proof.both _ _ _ _ _ _ _ q54 q55 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q57 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q58 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 b) q57
     let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (f n) 1 Cash.Proof.eps)
     let q60 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)
     have q61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (f n)) q58 (@Cash.Proof.ajs ℝ q5 q59 q60)
     have q62 := Cash.Proof.normSub _ _ _ _ _ q53 (Cash.Proof.normNeg _ _ _ q61 q56) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     let q65 := Cash.Proof.pre q47 1 Cash.Proof.eps
     have q66 := @Cash.Proof.cLeaf ℝ q5 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q67 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q47) q66
     let q68 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
     let q69 := Cash.Proof.leaf ⟨0, 1, 0⟩ q65
     have q70 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q20) q67 (@Cash.Proof.aj ℝ q5 q68 q69)
     have q72 := fun (q64 : q47 = q20) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q70 q64
     have q74 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q67 (@Cash.Proof.azl ℝ q5 q69)
     have q76 := fun (q73 : q47 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q74 q73
     have q77 := And.right (And.right (@Cash.Rules.max_rule ℝ q5 q20 0))
     have q79 := @Cash.Proof.cLeaf ℝ q5 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q80 := Cash.Proof.leaf ⟨0, 1, 0⟩ q24
     have q81 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q20) (@Cash.Proof.normNeg ℝ _ q4 q25 q80 q18 q79) (@Cash.Proof.aj ℝ q5 q68 q80)
     have q82 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q81 (And.left (Cash.Rules.realCeil q4))
     have q83 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (f n)) q6 (@Cash.Proof.azr ℝ q5 q59)
     have q84 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q83 hf
     have q87 := fun (q85 : 0 < q13) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q13 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q13) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q5)
       (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q85
     have q89 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre η 1 Cash.Proof.eps)
     have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (log 2) _ _ _ 1 q89) rfl
     have q91 := Cash.Proof.mulL _ _ _ _ _ _ q12 q90 (@Cash.Proof.ajs ℝ _ q41 _)
     have q92 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ η _ _ _ (@Cash.Proof.normAtom ℝ q5 (d e)) (@Cash.Proof.normAtom ℝ _ η) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q5 (log 2)) q91
     let q93 := Cash.Proof.pre (log 2) 1 (Cash.Proof.pre η 1 Cash.Proof.eps)
     have q94 := @Cash.Proof.cLeaf ℝ q5 q93 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q95 := @Cash.Proof.cLeaf ℝ q5 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q96 := Cash.Proof.leaf ⟨0, 1, 0⟩ q93
     let q97 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
     have q98 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q93) q41 q96 q97 Cash.Proof.z Cash.Proof.z Cash.Proof.z q94 q95 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q99 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) (Cash.Proof.normNeg _ _ _ q92 q98) (@Cash.Proof.azl ℝ _ _)
     have q101 := fun (q88 : q3 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q99 q88
     have q102 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q3))
     have q104 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre η 1 Cash.Proof.eps))
     have q105 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 η) q6 q104
     have q106 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q105 hη
     have q107 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q106 q10 q90) (Cash.Proof.hmul _ _ _ _ _ q9 q10 q12) (@Cash.Proof.aj ℝ _ _ q41)
     have q109 := fun (q103 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.node q96 q97)) => have q108 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q103 q107 (@Cash.Proof.both ℝ _ q96 q97 _ q41 _ _ _ (@Cash.Proof.cLeaf ℝ _ q93 _ _
       (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q39 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q108 :)
     have q110 := Or.resolve_right (Or.imp q87 q101 (And.left q102)) q109
     have q111 := @Cash.Proof.cLeaf ℝ q5 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q112 := Cash.Proof.left1 _ _ _ _ _ q111 (@Cash.Proof.azr ℝ q5 q68)
     have q113 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q82 (Cash.Proof.hmul _ _ _ _ _ q84 q110 q16) q112
     have q114 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q47 q20 _ q26 _ (@Cash.Proof.normAtom ℝ q5 q47) q23 (@Cash.Proof.ajs ℝ _ _ q26)) (And.left (@Cash.Rules.max_rule ℝ q5 q20 0))
     have q115 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q113 q114 (@Cash.Proof.right0 ℝ _ q26 _ q68 _ _ q22 (@Cash.Proof.azl ℝ _ _))
     have q116 := @Cash.Proof.cLeaf ℝ q5 q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q118 := fun (q78 : Cash.Proof.Holds Cash.Proof.Kind.eq q69) => have q117 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q78 q115 q116 :); (Cash.Proof.hfalse q117 :)
     have q119 := @Cash.Proof.preR ℝ _ (log 2) q21 Cash.Proof.eps q21 1 (@Cash.Proof.epsR ℝ q5 q21)
     have q120 := @Cash.Proof.preR ℝ _ (d e) q21 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) q31 1 q119
     have q121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q120 (@Eq.refl Bool true)
     have q122 := Cash.Proof.preR (d e) _ _ _ 1 (Cash.Proof.preL q47 _ _ _ 1 q11)
     have q123 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q122 (@Eq.refl Bool true)
     let q124 := Cash.Proof.leaf ⟨1, 0, 0⟩ q42
     let q125 := Cash.Proof.pre (d e) 1 q50
     let q126 := Cash.Proof.leaf ⟨0, 1, 0⟩ q125
     have q127 := Cash.Proof.mulL _ _ _ _ _ _ q121 q123 (@Cash.Proof.ajs ℝ q5 q124 q126)
     have q128 := Cash.Proof.heqMul _ _ _ (Or.resolve_right (Or.imp q72 q76 q77) q118) q127
     have q129 := @Cash.Proof.preR ℝ _ η q14 Cash.Proof.eps q14 1 (@Cash.Proof.epsR ℝ q5 q14)
     let q130 := Cash.Proof.pre η 1 q14
     have q131 := @Cash.Proof.preR ℝ _ (log 2) q14 (Cash.Proof.pre η 1 Cash.Proof.eps) q130 1 q129
     have q132 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (f n) _ _ _ 1 q131) rfl
     have q133 := Cash.Proof.preR (log 2) _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q14)
     have q134 := @Cash.Proof.preR ℝ _ (d e) q14 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) q35 1 q133
     have q135 := @Cash.Proof.preL ℝ _ (f n) q14 q39 (Cash.Proof.pre (d e) 1 q35) 1 q134
     have q136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q135 (@Eq.refl Bool true)
     have q137 := Cash.Proof.mulR _ _ _ _ _ _ q132 q136 (@Cash.Proof.ajs ℝ _ _ _)
     have q138 := Cash.Proof.normMul _ _ _ _ _ (@Eq.trans ℝ _ _ q25 (@Cash.Rules.div_rule ℝ q5 (f n) q3) q17) q92 q137
     have q139 := @Cash.Proof.cLeaf ℝ q5 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q140 := Cash.Proof.pre (f n) 1 (Cash.Proof.pre (log 2) 1 q130)
     have q141 := @Cash.Proof.cLeaf ℝ q5 q140 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q142 := Cash.Proof.both _ _ _ _ _ _ _ q139 q141 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q143 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (f n)) (Cash.Proof.normNeg _ _ _ q138 q142) (@Cash.Proof.right1 ℝ _ _ _ q59 _ _ (@Cash.Proof.ajs ℝ _ q59 _) (@Cash.Proof.aj ℝ _ _ _))
     have q144 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q143 eq
     have q145 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normMul ℝ _ q4 _ q25 _ _ q18 (@Cash.Proof.normMul ℝ _ η _ _ _ _ (@Cash.Proof.normAtom ℝ q5 η) (@Cash.Proof.normAtom ℝ q5 (log 2)) q90) q132) (@Cash.Proof.normNeg ℝ _ _ _ _
       (@Cash.Proof.normAdd ℝ _ b _ _ q41 _ (@Cash.Proof.normAtom ℝ q5 b) (@Cash.Proof.normMul ℝ _ _ _ _ _ q41 (@Cash.Proof.normAtom ℝ q5 (d e)) (@Cash.Proof.normAtom ℝ q5 (log 2)) q12) (@Cash.Proof.aj ℝ _ _ q41))
       (@Cash.Proof.both ℝ _ _ q41 q60 q97 _ _ _ q57 q95 (@Cash.Proof.azl ℝ q5 Cash.Proof.z))) (@Cash.Proof.right1 ℝ _ q60 q97 _ _ _ (@Cash.Proof.ajs ℝ _ _ q97) (@Cash.Proof.aj ℝ _ q60 _))
     have q146 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q145 (hlo e)
     have q147 := @Cash.Proof.cLeaf ℝ q5 q140 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q148 := @Cash.Proof.right1 ℝ _ q97 (Cash.Proof.leaf ⟨1, 0, 0⟩ q140) (Cash.Proof.leaf ⟨0, 1, 0⟩ q140) Cash.Proof.z q97 q147 (@Cash.Proof.azr ℝ q5 q97)
     have q149 := Cash.Proof.left0 _ _ _ _ _ q148 (@Cash.Proof.aj ℝ q5 q97 q59)
     let q150 := Cash.Proof.leaf ⟨0, 1, 0⟩ q43
     let q151 := Cash.Proof.node q97 q59
     have q152 := Cash.Proof.left1 _ _ _ _ _ q149 (@Cash.Proof.aj ℝ q5 q150 q151)
     have q153 := @Cash.Proof.aj ℝ q5 q60 (Cash.Proof.node q150 q151)
     have q154 := Cash.Proof.hadd _ _ _ _ _ q144 q146 (Cash.Proof.right1 _ _ _ _ _ q152 q153)
     have q155 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q128 q154 (@Cash.Proof.both ℝ _ q126 q124 q60 _ _ _ _ (@Cash.Proof.aj ℝ _ q126 q60) (@Cash.Proof.right0 ℝ _ q150 q151 q124 _ _ (@Cash.Proof.aj ℝ _ q124 q150)
       (@Cash.Proof.aj ℝ _ _ q151)) (@Cash.Proof.aj ℝ _ _ _))
     have q156 := @Cash.Proof.cLeaf ℝ q5 q125 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q157 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q125) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) q126 q60 Cash.Proof.z Cash.Proof.z Cash.Proof.z q156 q57 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q158 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (f n) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q159 := Cash.Proof.right1 _ _ _ _ _ q158 (@Cash.Proof.azr ℝ q5 q97)
     let q160 := Cash.Proof.node q124 q150
     have q161 := Cash.Proof.right1 _ _ _ _ _ q159 (@Cash.Proof.aj ℝ q5 q160 q97)
     have q162 := Cash.Proof.both _ _ _ _ _ _ _ q157 q161 (@Cash.Proof.azl ℝ q5 (Cash.Proof.node q160 q97))
     have q165 := fun (q1 : ¬d e * (Nat.cast ⌈q4⌉₊ * log 2) ≤ f n - b) => have q63 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q62 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
       have q163 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q63 q155 q162 :); have q164 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q45 q163 (@Cash.Proof.both ℝ _ _ q41 q160 q97 _ _ _
       (@Cash.Proof.both ℝ _ _ _ q124 q150 _ _ _ (@Cash.Proof.cLeaf ℝ _ q42 _ _ (@Eq.refl Bool true)) q139 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) q95 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q164 :)
     exact Classical.byContradiction q165)
  · (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := (d e + η) * log 2
     let q4 := f n / q3
     let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q7 : ℝ := Int.cast ⌈q4⌉
     let q8 := max q7 0
     let q9 := Cash.Proof.pre q8 1 Cash.Proof.eps
     have q10 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q8) q10
     let q12 := Cash.Proof.pre q7 1 Cash.Proof.eps
     let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
     let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
     have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q7) q11 (@Cash.Proof.ajs ℝ q6 q13 q14)
     have q17 := fun (q5 : q8 = q7) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q15 q5
     have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q11 (@Cash.Proof.azl ℝ q6 q14)
     have q21 := fun (q18 : q8 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q19 q18
     have q22 := And.right (And.right (@Cash.Rules.max_rule ℝ q6 q7 0))
     let q24 := q3⁻¹
     let q25 := Cash.Proof.pre q24 1 Cash.Proof.eps
     have q26 := Cash.Proof.preL (f n) _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q25)
     have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 (@Eq.refl Bool true)
     have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (f n)) (@Cash.Proof.normAtom ℝ q6 q24) q27
     have q29 := Eq.trans (@Cash.Rules.div_rule ℝ q6 (f n) q3) q28
     let q30 := Cash.Proof.pre (f n) 1 q25
     have q31 := @Cash.Proof.cLeaf ℝ q6 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q7) (Cash.Proof.normNeg _ _ _ q29 q31) (@Cash.Proof.ajs ℝ _ q13 _)
     have q33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 (And.left (Cash.Rules.realCeil q4))
     have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     let q35 := Cash.Proof.pre (f n) 1 Cash.Proof.eps
     let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ q35
     have q37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (f n)) q34 (@Cash.Proof.azr ℝ q6 q36)
     have q38 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q37 hf
     have q41 := fun (q39 : 0 < q24) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q24 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q24) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q6)
       (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q39
     have q43 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
     have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL η _ _ _ 1 q43) rfl
     have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d e) _ _ _ 1 q43) rfl
     let q46 := Cash.Proof.pre η 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
     let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
     let q48 := Cash.Proof.pre (d e) 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
     let q49 := Cash.Proof.leaf ⟨1, 0, 0⟩ q48
     have q50 := Cash.Proof.mulL _ _ _ _ _ _ q44 q45 (@Cash.Proof.ajs ℝ q6 q47 q49)
     have q51 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ η _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ η) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q6 (log 2)) q50
     have q52 := @Cash.Proof.cLeaf ℝ q6 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q53 := @Cash.Proof.cLeaf ℝ q6 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q54 := Cash.Proof.leaf ⟨0, 1, 0⟩ q48
     let q55 := Cash.Proof.leaf ⟨0, 1, 0⟩ q46
     have q56 := @Cash.Proof.both ℝ _ q49 q47 q54 q55 Cash.Proof.z Cash.Proof.z Cash.Proof.z q52 q53 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) (Cash.Proof.normNeg _ _ _ q51 q56) (@Cash.Proof.azl ℝ _ _)
     have q59 := fun (q42 : q3 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q57 q42
     have q60 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 q3))
     let q62 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre η 1 Cash.Proof.eps)
     have q63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 η) q34 (@Cash.Proof.azr ℝ q6 q62)
     have q64 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q63 hη
     let q65 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d e) 1 Cash.Proof.eps)
     have q66 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (d e)) q34 (@Cash.Proof.azr ℝ q6 q65)
     have q67 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q66 (h e)
     have q68 := Cash.Proof.hadd _ _ _ _ _ q64 q67 (@Cash.Proof.aj ℝ q6 q62 q65)
     have q69 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (log 2)) q34 (@Cash.Proof.azr ℝ _ _)) log2pos
     have q70 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q68 q69 q50
     have q71 := @Cash.Proof.cLeaf ℝ q6 q48 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q72 := @Cash.Proof.cLeaf ℝ q6 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q73 := Cash.Proof.both _ _ _ _ _ _ _ q71 q72 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q75 := fun (q61 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.node q54 q55)) => have q74 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q61 q70 q73 :); (Cash.Proof.hfalse q74 :)
     have q76 := Or.resolve_right (Or.imp q41 q59 (And.left q60)) q75
     have q77 := @Cash.Proof.cLeaf ℝ q6 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q78 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
     have q79 := @Cash.Proof.normNeg ℝ _ q7 q13 q78 (@Cash.Proof.normAtom ℝ q6 q7) q77
     let q80 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
     have q81 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q8) q79 (@Cash.Proof.aj ℝ q6 q80 q78)
     have q82 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q81 (And.left (@Cash.Rules.max_rule ℝ q6 q7 0))
     have q83 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q38 q76 q27) q82 (@Cash.Proof.right1 ℝ _ q80 q78 _ _ _ (@Cash.Proof.aj ℝ _ _ q78) (@Cash.Proof.aj ℝ _ q80 _))
     have q84 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q33 q83 (@Cash.Proof.right1 ℝ _ q80 _ _ _ q80 (@Cash.Proof.both ℝ _ _ q13 _ q78 _ _ _ (@Cash.Proof.cLeaf ℝ _ q30 _ _ (@Eq.refl Bool true)) q77 (@Cash.Proof.azl ℝ q6 Cash.Proof.z))
       (@Cash.Proof.azr ℝ _ q80))
     have q85 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q87 := fun (q23 : Cash.Proof.Holds Cash.Proof.Kind.eq q14) => have q86 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q23 q84 q85 :); (Cash.Proof.hfalse q86 :)
     have q88 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q9) (@Eq.refl Bool true)
     have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q12) (@Eq.refl Bool true)
     have q90 := @Cash.Proof.mulL ℝ _ q14 q13 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q80 q78 (Cash.Proof.node q80 q78) q88 q89 (@Cash.Proof.aj ℝ q6 q80 q78)
     have q91 := Cash.Proof.heqMul _ _ _ (Or.resolve_right (Or.imp q17 q21 q22) q87) q90
     have q92 := Cash.Proof.preR (d e) _ _ _ 1 (Cash.Proof.preL q8 _ _ _ 1 q43)
     have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q92 (@Eq.refl Bool true)
     have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR ℝ _ η q9 _ _ 1 (Cash.Proof.preL q8 _ _ _ 1 q43)) rfl
     let q95 := Cash.Proof.pre q8 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
     let q96 := Cash.Proof.pre (d e) 1 q95
     let q97 := Cash.Proof.leaf ⟨1, 0, 0⟩ q96
     let q98 := Cash.Proof.pre η 1 q95
     let q99 := Cash.Proof.leaf ⟨1, 0, 0⟩ q98
     have q100 := Cash.Proof.mulR _ _ _ _ _ _ q93 q94 (@Cash.Proof.aj ℝ q6 q97 q99)
     have q101 := Cash.Proof.preR (log 2) _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q12)
     let q102 := Cash.Proof.pre (log 2) 1 q12
     have q103 := @Cash.Proof.preR ℝ _ (d e) q12 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) q102 1 q101
     have q104 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q103 (@Eq.refl Bool true)
     have q105 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR η _ _ _ 1 q101) rfl
     let q106 := Cash.Proof.pre (d e) 1 q102
     let q107 := Cash.Proof.pre η 1 q102
     have q108 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q106) (Cash.Proof.leaf ⟨0, 1, 0⟩ q107)
     have q109 := Cash.Proof.mulL _ _ _ _ _ _ q100 (Cash.Proof.mulR _ _ _ _ _ _ q104 q105 q108) (@Cash.Proof.both ℝ _ q97 q99 _ _ _ _ _ (@Cash.Proof.aj ℝ _ q97 _) (@Cash.Proof.aj ℝ _ q99 _) (@Cash.Proof.aj ℝ _ _ _))
     have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q8 _ _ _ 1 q43) rfl
     have q111 := Eq.trans (Cash.Rules.realNCeil q4) (@Eq.trans ℝ _ q8 q80 (@Cash.Rules.castIntToNat ℝ _ _) (@Cash.Proof.normAtom ℝ q6 q8))
     have q112 := Cash.Proof.normMul _ _ _ _ _ q111 (@Cash.Proof.normAtom ℝ q6 (log 2)) q110
     have q113 := @Cash.Proof.preL ℝ _ η Cash.Proof.eps q95 q95 1 (@Cash.Proof.epsL ℝ q6 q95)
     have q114 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q113 (@Eq.refl Bool true)
     have q115 := Cash.Proof.preL (d e) _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q95)
     have q116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q115 (@Eq.refl Bool true)
     have q117 := @Cash.Proof.mulL ℝ _ q62 q65 (Cash.Proof.leaf ⟨1, 0, 0⟩ q95) q99 q97 (Cash.Proof.node q97 q99) q114 q116 (@Cash.Proof.ajs ℝ q6 q99 q97)
     have q118 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ η q65 q62 _ (@Cash.Proof.normAtom ℝ q6 (d e)) (@Cash.Proof.normAtom ℝ q6 η) (@Cash.Proof.ajs ℝ _ q65 q62)) q112 q117
     have q119 := @Cash.Proof.cLeaf ℝ q6 q96 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q120 := @Cash.Proof.cLeaf ℝ q6 q98 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q121 := Cash.Proof.leaf ⟨0, 1, 0⟩ q96
     let q122 := Cash.Proof.leaf ⟨0, 1, 0⟩ q98
     have q123 := @Cash.Proof.both ℝ _ q97 q99 q121 q122 Cash.Proof.z Cash.Proof.z Cash.Proof.z q119 q120 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q124 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (f n)) (Cash.Proof.normNeg _ _ _ q118 q123) (@Cash.Proof.right1 ℝ _ q121 q122 q36 _ _ (@Cash.Proof.ajs ℝ _ q36 q122) (@Cash.Proof.aj ℝ _ q121 _))
     have q126 := @Cash.Proof.preL ℝ _ (log 2) Cash.Proof.eps q30 q30 1 (@Cash.Proof.epsL ℝ q6 q30)
     let q127 := Cash.Proof.pre (log 2) 1 q30
     have q128 := @Cash.Proof.preL ℝ _ (d e) (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) q30 q127 1 q126
     have q129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q128 (@Eq.refl Bool true)
     have q130 := @Cash.Proof.preL ℝ _ (log 2) Cash.Proof.eps q12 q12 1 (@Cash.Proof.epsL ℝ q6 q12)
     have q131 := @Cash.Proof.preL ℝ _ (d e) (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) q12 q102 1 q130
     have q132 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q131 (@Eq.refl Bool true)
     have q133 := Cash.Proof.mulR _ _ _ _ _ _ q129 q132 (@Cash.Proof.ajs ℝ _ _ _)
     have q134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL η _ _ _ 1 q130) rfl
     have q135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL η _ _ _ 1 q126) rfl
     let q136 := Cash.Proof.pre η 1 q127
     let q137 := Cash.Proof.leaf ⟨0, 1, 0⟩ q136
     let q138 := Cash.Proof.leaf ⟨1, 0, 0⟩ q107
     have q139 := Cash.Proof.mulR _ _ _ _ _ _ q135 q134 (@Cash.Proof.ajs ℝ q6 q137 q138)
     let q140 := Cash.Proof.leaf ⟨1, 0, 0⟩ q106
     let q141 := Cash.Proof.pre (d e) 1 q127
     let q142 := Cash.Proof.leaf ⟨0, 1, 0⟩ q141
     have q143 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.node q140 q142) (Cash.Proof.node q138 q137)
     have q144 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q70 q33 (Cash.Proof.mulL _ _ _ _ _ _ q133 q139 q143)
     have q145 := @Cash.Proof.preR ℝ _ (log 2) q30 Cash.Proof.eps q30 1 (@Cash.Proof.epsR ℝ q6 q30)
     have q146 := @Cash.Proof.preR ℝ _ (d e) q30 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) q127 1 q145
     have q147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q146 (@Eq.refl Bool true)
     have q148 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR η _ _ _ 1 q145) rfl
     let q149 := Cash.Proof.leaf ⟨1, 0, 0⟩ q141
     let q150 := Cash.Proof.leaf ⟨1, 0, 0⟩ q136
     have q151 := Cash.Proof.mulR _ _ _ _ _ _ q147 q148 (@Cash.Proof.ajs ℝ q6 q149 q150)
     have q152 := Cash.Proof.normMul _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.div_rule ℝ q6 (f n) q3) q28) q51 q151
     have q153 := @Cash.Proof.cLeaf ℝ q6 q136 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q154 := @Cash.Proof.cLeaf ℝ q6 q141 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q155 := @Cash.Proof.both ℝ _ q150 q149 q137 q142 Cash.Proof.z Cash.Proof.z Cash.Proof.z q153 q154 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q156 := @Cash.Proof.normNeg ℝ _ (f n / q3 * q3) (Cash.Proof.node q150 q149) (Cash.Proof.node q137 q142) q152 q155
     have q157 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (f n)) q156 (@Cash.Proof.right1 ℝ _ q137 q142 q36 _ _ (@Cash.Proof.ajs ℝ _ q36 q142) (@Cash.Proof.aj ℝ _ q137 _))
     have q158 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q157 eq
     have q159 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q136) (@Eq.refl Bool true)
     have q160 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q141) (@Eq.refl Bool true)
     have q161 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q35) rfl
     let q162 := Cash.Proof.leaf ⟨0, 1, 0⟩ q35
     let q163 := Cash.Proof.node q149 q162
     have q164 := @Cash.Proof.mulL ℝ _ q142 q36 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q149 q162 q163 q160 q161 (@Cash.Proof.aj ℝ q6 q149 q162)
     have q165 := Cash.Proof.mulL _ _ _ _ _ _ q159 q164 (@Cash.Proof.aj ℝ q6 q150 q163)
     have q166 := @Cash.Proof.cLeaf ℝ q6 q136 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q167 := @Cash.Proof.left1 ℝ _ q138 q137 q150 Cash.Proof.z q138 q166 (@Cash.Proof.azr ℝ q6 q138)
     have q168 := @Cash.Proof.cLeaf ℝ q6 q141 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q169 := @Cash.Proof.right0 ℝ _ q149 q162 q142 Cash.Proof.z q162 q168 (@Cash.Proof.azl ℝ q6 q162)
     let q170 := Cash.Proof.node q140 q162
     have q171 := @Cash.Proof.left1 ℝ _ q140 q142 q163 q162 q170 q169 (@Cash.Proof.aj ℝ q6 q140 q162)
     have q172 := Cash.Proof.both _ _ _ _ _ _ _ q167 q171 (@Cash.Proof.aj ℝ q6 q138 q170)
     have q173 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q144 (Cash.Proof.heqMul _ _ _ q158 q165) q172
     have q174 := @Cash.Proof.cLeaf ℝ q6 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q175 := @Cash.Proof.right1 ℝ _ q140 q162 q36 Cash.Proof.z q140 q174 (@Cash.Proof.azr ℝ q6 q140)
     let q176 := Cash.Proof.node q122 q140
     have q177 := @Cash.Proof.left1 ℝ _ q122 q36 q170 q140 q176 q175 (@Cash.Proof.aj ℝ q6 q122 q140)
     have q178 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q121 q138) q176
     have q179 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q121 q138) q177 q178
     have q182 := fun (q1 : ¬f n ≤ (d e + η) * (Nat.cast ⌈q4⌉₊ * log 2)) => have q125 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q124 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
       have q180 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q125 q173 q179 :); have q181 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q91 q109) q180 (@Cash.Proof.both ℝ _ _ _ _ q176 _ _ _
       (@Cash.Proof.both ℝ _ q97 _ q121 q138 _ _ _ q119 (@Cash.Proof.cLeaf ℝ _ q107 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.both ℝ _ q99 _ q122 q140 _ _ _ q120 (@Cash.Proof.cLeaf ℝ _ q106 _ _
       (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q181 :)
     exact Classical.byContradiction q182)

variable [Nonempty V] [Fintype S] [Nonempty S]

set_option maxHeartbeats 4000000 in
theorem calibrate (i : V → S) (hi : ∃ f, f ∘ i = id)
    {d} (hd : Modular.Distances V d) (hs : 0 < ∑ e : V × V, d e.1 e.2)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Market V S, P.inc = i ∧ Calibrated P d δ := by
  obtain ⟨W,q,hq,eq⟩ := hd
  let p := QPrice.ofUnitPrice q
  have hp a b : p.dist a b = d a b := by
    rw [eq,p.dist_eq]
    exact QPrice.ofPrice_width _ _ _ (by simp)

  have hc : (0:ℝ) < Fintype.card (V × V) := by positivity
  let η := δ / (2 * (Fintype.card (V × V):ℝ))
  have hη : 0 < η := by (set_option backward.isDefEq.respectTransparency false in
                         rename_i qqi1 _ _ _
                         let qq2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                         have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         let qq4 : ℝ := 2 * Nat.cast (Fintype.card (V × V))
                         have qq5 := @Cash.Proof.epsL ℝ qq2 (Cash.Proof.pre qq4⁻¹ 1 Cash.Proof.eps)
                         have qq6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL δ _ _ _ 1 qq5) (@Eq.refl Bool true)
                         have qq7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 δ) (@Cash.Proof.normAtom ℝ qq2 (qq4⁻¹)) qq6
                         have qq8 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre δ 1 (Cash.Proof.pre qq4⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have qq9 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ qq2 δ qq4) qq7) qq8
                         have qq10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq2) qq9 (@Cash.Proof.azl ℝ _ _)
                         have qq12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq2) (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                         have qq13 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre δ 1 Cash.Proof.eps))
                         have qq14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 δ) qq12 qq13
                         have qq15 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq14 hδ
                         have qq18 := fun (qq16 : 0 < qq4⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (qq4⁻¹)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ qq2)
                           (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) qq16
                         let qq20 : ℝ := Cash.Proof.pre (Nat.cast (Fintype.card (V × V))) 1 Cash.Proof.eps
                         have qq21 := @Cash.Proof.cLeaf ℝ qq2 qq20 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                         have qq22 := @Cash.Proof.normAtom ℝ qq2 (Nat.cast (Fintype.card (V × V)))
                         have qq23 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq2 qq20) rfl
                         have qq24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq2 2) qq22 qq23
                         have qq25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq2) (Cash.Proof.normNeg _ _ _ qq24 qq21) (@Cash.Proof.azl ℝ _ _)
                         have qq27 := fun (qq19 : qq4 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq25 qq19
                         have qq28 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq2 qq4))
                         have qq30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq2 qq20) rfl
                         have qq31 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ qq22 qq12 (@Cash.Proof.azr ℝ _ _)) hc
                         have qq32 := Cash.Proof.hmul _ _ _ _ _ qq31 (@Cash.Proof.hpos ℝ qq2 (⟨2, 0, 0⟩) rfl) qq30
                         have qq33 := @Cash.Proof.cLeaf ℝ qq2 qq20 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have qq35 := fun (qq29 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 2, 0⟩ qq20)) => have qq34 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq29 qq32 qq33 :); (Cash.Proof.hfalse qq34 :)
                         have qq36 := Or.resolve_right (Or.imp qq18 qq27 (And.left qq28)) qq35
                         have qq38 := fun (qq1 : ¬0 < η) => have qq11 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq10 (Cash.Proof.negLT _ _ _ qq1) :); have qq37 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq11
                           (Cash.Proof.hmul _ _ _ _ _ qq15 qq36 qq6) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) :); (Cash.Proof.hfalse qq37 :)
                         exact Classical.byContradiction qq38)
  let b := p.width Finset.univ * log (Fintype.card (V × V)) + 1
  obtain ⟨n,m,k,hn,hm,em,hk⟩ :=
    degrees (d := fun e : V × V => d e.1 e.2)
      (fun e => by rw [← hp]; exact p.dist_nonneg ..) hs hη b
  let A (e : V × V) := Pattern.line e.1 e.2 (k e)
  let D := Pattern.pi (fun e : V × V => Pattern.line e.1 e.2 n)
  let Y := Pattern.group A
  have hD : D.cost p = m := by
    simp only [D, Pattern.cost_pi, Pattern.cost_line, hp, ← Finset.sum_mul]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 _ _ _
     let qq2 := ∑ i : V × V, d i.1 i.2
     have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let qq4 := qq2 * (Nat.cast n * log (OfNat.ofNat (nat_lit 2)))
     let qq6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have qq7 := @Cash.Proof.epsL ℝ qq6 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
     have qq8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast n) _ _ _ 1 qq7) rfl
     have qq9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 (Nat.cast n)) (@Cash.Proof.normAtom ℝ qq6 (log 2)) qq8
     let qq10 := Cash.Proof.pre (Nat.cast n) 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
     have qq11 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL ℝ qq6 qq10)
     have qq12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq11 (@Eq.refl Bool true)
     have qq13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq2) qq9 qq12
     let qq14 := Cash.Proof.pre qq2 (nat_lit 1) qq10
     have qq15 := @Cash.Proof.cLeaf ℝ qq6 qq14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 m) (Cash.Proof.normNeg _ _ _ qq13 qq15) (@Cash.Proof.ajs ℝ _ _ _)
     have qq17 := fun (qq5 : Cash.Proof.cmp Cash.Proof.Kind.gt qq4 m) => Cash.Proof.certify _ _ _ _ qq16 qq5
     let qq19 := Cash.Proof.pre m 1 Cash.Proof.eps
     have qq20 := @Cash.Proof.cLeaf ℝ qq6 qq19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq6 m) qq20
     have qq22 := Cash.Proof.normSub _ _ _ _ _ qq13 qq21 (@Cash.Proof.aj ℝ _ _ _)
     have qq23 := fun (qq18 : Cash.Proof.cmp Cash.Proof.Kind.gt m qq4) => Cash.Proof.certify _ _ _ _ qq22 qq18
     let qq25 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq14
     have qq26 := @Cash.Proof.preR ℝ _ qq2 qq10 Cash.Proof.eps qq10 1 (@Cash.Proof.epsR ℝ qq6 qq10)
     have qq27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq26 (@Eq.refl Bool true)
     have qq28 := Cash.Proof.normMul _ _ _ _ _ qq9 (@Cash.Proof.normAtom ℝ qq6 qq2) qq27
     have qq29 := Cash.Proof.normSub _ _ _ _ _ qq28 qq21 (@Cash.Proof.aj ℝ _ _ _)
     have qq30 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq29 em
     have qq31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq14) (@Eq.refl Bool true)
     have qq32 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq19) rfl
     have qq33 := @Cash.Proof.aj ℝ qq6 qq25 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq19)
     have qq34 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq14) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq19) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq25 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq19)
       (Cash.Proof.node qq25 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq19)) qq31 qq32 qq33
     have qq35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq14) rfl
     have qq36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq19) rfl
     have qq37 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq14) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq19)
     have qq38 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ qq30 qq34) (Cash.Proof.mulL _ _ _ _ _ _ qq35 qq36 qq37)
     have qq40 := fun (qq24 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node qq25 (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq19))) => have qq39 := (Cash.Proof.hadd _ _ _ _ _ qq24 qq38
       (@Cash.Proof.both ℝ _ qq25 _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq14 _ _ (@Eq.refl Bool true)) qq20 (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse qq39 :)
     have qq43 := fun (qq1 : ¬qq4 = m) => have qq41 := (Or.resolve_left (Or.imp qq17 qq23 (Cash.Proof.neCases _ _ _ qq1)) qq40 :); have qq42 := (Cash.Proof.hadd _ _ _ _ _ qq41 (Cash.Proof.heqMul _ _ _ qq30 qq34)
       (@Cash.Proof.both ℝ _ _ _ qq25 _ _ _ _ qq15 (@Cash.Proof.cLeaf ℝ _ qq19 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse qq42 :)
     exact Classical.byContradiction qq43)
  have hY : Y.cost p < m := by
    have ha e : (A e).cost p ≤ m - b := by
      simpa [A, Pattern.cost_line, hp] using (hk e).2.1
    exact lt_of_le_of_lt (Pattern.group_le A p ha) (by (set_option backward.isDefEq.respectTransparency false in
                                                        rename_i qqi1 _ _ _
                                                        let qq2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                        have qq3 := @Cash.Proof.normAtom ℝ qq2 (QPrice.width p Finset.univ)
                                                        have qq4 := @Cash.Proof.normAtom ℝ qq2 (log (Nat.cast (Fintype.card (V × V))))
                                                        have qq5 := @Cash.Proof.epsL ℝ qq2 (Cash.Proof.pre (log (Nat.cast (Fintype.card (V × V)))) 1 Cash.Proof.eps)
                                                        have qq6 := Cash.Proof.preL (QPrice.width p Finset.univ) _ _ _ 1 qq5
                                                        have qq7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq6 (@Eq.refl Bool true)
                                                        have qq8 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ qq3 qq4 qq7) (@Cash.Proof.normOne ℝ qq2) (@Cash.Proof.ajs ℝ _ _ _)
                                                        have qq9 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have qq10 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (QPrice.width p Finset.univ) 1 (Cash.Proof.pre (log (Nat.cast (Fintype.card (V × V)))) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩)
                                                          (⟨0, 1, 0⟩) rfl
                                                        have qq11 := Cash.Proof.both _ _ _ _ _ _ _ qq9 qq10 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                                        have qq12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 m) (Cash.Proof.normNeg _ _ _ qq8 qq11) (@Cash.Proof.ajs ℝ _ _ _)
                                                        have qq13 := Cash.Proof.normAdd _ _ _ _ _ qq12 (Cash.Proof.normMul _ _ _ _ _ qq3 qq4 qq7) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
                                                          (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                        have qq14 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre m 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have qq15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 m) qq14
                                                        have qq16 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                        have qq17 := Cash.Proof.normSub _ _ _ _ _ qq13 qq15 (Cash.Proof.left1 _ _ _ _ _ qq14 qq16)
                                                        have qq19 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have qq21 := fun (qq1 : ¬m - b + QPrice.width p Finset.univ * log (Nat.cast (Fintype.card (V × V))) < m) => have qq18 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq17
                                                          (@Cash.Proof.negLT ℝ _ _ m qq1) :); have qq20 := (Cash.Proof.hadd _ _ _ _ _ qq18 (@Cash.Proof.hpos ℝ qq2 (⟨1, 0, 0⟩) rfl) qq19 :); (Cash.Proof.hfalse qq20 :)
                                                        exact Classical.byContradiction qq21))
  have hsep : ¬ Modular.Comparison D.L (D.asTensor ℚ) Y.L (Y.asTensor ℚ) := by
    intro h
    have : D.cost p ≤ Y.cost p := by
      rw [← WithBot.coe_le_coe, ← Pattern.val, ← Pattern.val]
      exact hq h
    (set_option backward.isDefEq.respectTransparency false in
     let qq2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have qq3 := @Cash.Proof.normAtom ℝ qq2 (Pattern.cost D (QPrice.ofUnitPrice q))
     have qq4 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (Pattern.cost D (QPrice.ofUnitPrice q)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq5 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Pattern.cost D (QPrice.ofUnitPrice q)) 1 Cash.Proof.eps))
     have qq6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 m) (Cash.Proof.normNeg _ _ _ qq3 qq4) qq5
     have qq7 := @Cash.Proof.certify _ qq2 Cash.Proof.Kind.eq _ _ _ qq6 hD
     have qq8 := @Cash.Proof.epsR ℝ qq2 (Cash.Proof.pre m 1 Cash.Proof.eps)
     have qq9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq8 rfl
     have qq10 := @Cash.Proof.epsR ℝ qq2 (Cash.Proof.pre (Pattern.cost D (QPrice.ofUnitPrice q)) 1 Cash.Proof.eps)
     have qq11 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq10 (@Eq.refl Bool true)
     have qq12 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre m 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Pattern.cost D (QPrice.ofUnitPrice q)) 1 Cash.Proof.eps))
     have qq13 := Cash.Proof.heqMul _ _ _ qq7 (Cash.Proof.mulL _ _ _ _ _ _ qq9 qq11 qq12)
     have qq14 := @Cash.Proof.normAtom ℝ qq2 (Pattern.cost Y (QPrice.ofUnitPrice q))
     have qq15 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (Pattern.cost Y (QPrice.ofUnitPrice q)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq16 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Pattern.cost Y (QPrice.ofUnitPrice q)) 1 Cash.Proof.eps))
     have qq17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 m) (Cash.Proof.normNeg _ _ _ qq14 qq15) qq16
     have qq18 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq17 hY
     have qq19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ qq14 (Cash.Proof.normNeg _ _ _ qq3 qq4) (@Cash.Proof.aj ℝ _ _ _)) this
     have qq20 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 Cash.Proof.eps))
     have qq21 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (Pattern.cost Y (QPrice.ofUnitPrice q)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq22 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq21 qq20) qq5
     have qq23 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq13 (Cash.Proof.hadd _ _ _ _ _ qq18 qq19 qq22) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) qq4 (@Cash.Proof.azl ℝ _ _))
     exact Classical.byContradiction (fun (qq1 : ¬False) => Cash.Proof.hfalse qq23))
  let r := ((n:ℝ)*log 2)⁻¹
  have hr : 0 < r := by (set_option backward.isDefEq.respectTransparency false in
                         rename_i qqi1 _ _ _
                         let qq2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                         have qq3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq2) (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                         have qq4 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                         have qq5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (Nat.cast n)) qq3 qq4
                         have qq6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq5 (@Cash.Rules.natNonneg ℝ qq2 n)
                         have qq7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ qq2)
                           (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) log2pos
                         have qq8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         have qq9 := @Cash.Proof.epsL ℝ qq2 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
                         have qq10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast n) _ _ _ 1 qq9) rfl
                         let qq12 := Nat.cast n * log 2
                         have qq13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.invOther ℝ _ qq12 qq12 _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (Nat.cast n)) (@Cash.Proof.normAtom ℝ _ _) qq10)
                           (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (Nat.cast n)) (@Cash.Proof.normAtom ℝ _ _) qq10) (@Cash.Proof.normAtom ℝ _ _)) qq3 (@Cash.Proof.azr ℝ _ _)
                         have qq15 := fun (qq11 : 0 < qq12⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq13 qq11
                         have qq17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (Nat.cast n)) (@Cash.Proof.normAtom ℝ qq2 (log 2)) qq10
                         let qq18 := Cash.Proof.pre (Nat.cast n) 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
                         have qq19 := @Cash.Proof.cLeaf ℝ qq2 qq18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have qq20 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq18)
                         have qq21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq2) (Cash.Proof.normNeg _ _ _ qq17 qq19) qq20
                         have qq23 := fun (qq16 : qq12 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq21 qq16
                         have qq24 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq2 qq12))
                         let qq26 := qq12⁻¹
                         let qq27 := Cash.Proof.pre qq26 1 Cash.Proof.eps
                         let qq28 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq27
                         have qq29 := @Cash.Proof.cLeaf ℝ qq2 qq27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         let qq30 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq27
                         have qq31 := @Cash.Proof.normNeg ℝ _ qq26 qq28 qq30 (@Cash.Proof.normAtom ℝ qq2 qq26) qq29
                         have qq32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq2) qq31 (@Cash.Proof.azl ℝ qq2 qq30)
                         let qq38 := Cash.Proof.pre (∑ e : V × V, d e.1 e.2) (nat_lit 1) Cash.Proof.eps
                         have qq39 := Cash.Proof.preL (log 2) _ _ _ 1 (@Cash.Proof.epsL ℝ qq2 qq38)
                         have qq40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast n) _ _ _ 1 qq39) (@Eq.refl Bool true)
                         have qq41 := @Cash.Proof.epsR ℝ qq2 (Cash.Proof.pre (Nat.cast n) (nat_lit 1) (Cash.Proof.pre (log (OfNat.ofNat (nat_lit 2))) (nat_lit 1) qq38))
                         have qq42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq41 (@Eq.refl Bool true)
                         have qq44 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre m 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have qq45 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 m) qq44
                         have qq46 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normMul ℝ _ qq12 _ _ _ _ qq17 (@Cash.Proof.normAtom ℝ _ _) qq40) qq45 (@Cash.Proof.aj ℝ _ _ _)
                         have qq47 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq46 em
                         have qq48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq2) (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                         have qq49 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 Cash.Proof.eps))
                         have qq50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 m) qq48 qq49
                         have qq51 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq50 hm
                         have qq52 := Cash.Proof.hadd _ _ _ _ _ qq47 qq51 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _))
                         have qq54 := fun (qq1 : ¬0 < r) => have qq33 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq32 (Cash.Proof.negLT _ _ _ qq1) :); have qq35 := (fun (qq25 : Cash.Proof.Holds Cash.Proof.Kind.gt qq28) =>
                           Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq25 qq33 qq29) :); have qq36 := (Or.resolve_left (Or.imp qq15 qq23 (And.left qq24)) qq35 :); have qq37 := (Cash.Proof.heq _ _
                           (Cash.Proof.hmul _ _ _ _ _ qq6 qq7 qq10) qq36 qq19 :); have qq43 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ qq37 qq40) qq42 :); have qq53 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq43 qq52
                           (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) :); (Cash.Proof.hfalse qq53 :)
                         exact Classical.byContradiction qq54)
  obtain ⟨P,eY,ei,ePm,v⟩ := Market.separate hsep hm hr hδ i hi
  refine ⟨P,ei, ?_⟩

  constructor
  · intro y hlo hhi
    let k' (e : V × V) := k e * log 2
    have kp e : 0 < k' e := by (set_option backward.isDefEq.respectTransparency false in
                                rename_i qqi1 _ _ _
                                let qq2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                have qq4 := @Cash.Proof.epsL ℝ qq2 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
                                have qq5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast (k e)) _ _ _ 1 qq4) rfl
                                have qq6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (Nat.cast (k e))) (@Cash.Proof.normAtom ℝ qq2 (log 2)) qq5
                                have qq7 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (Nat.cast (k e)) 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have qq8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq2) (Cash.Proof.normNeg _ _ _ qq6 qq7) (@Cash.Proof.azl ℝ _ _)
                                have qq10 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ qq2) (@Cash.Proof.azl ℝ _ _))
                                  (@Cash.Proof.azr ℝ _ _)) hc
                                let qq12 : ℝ := Nat.cast (Fintype.card (V × V))
                                let qq13 := 2 * qq12
                                let qq14 := qq13⁻¹
                                have qq16 := fun (qq11 : 0 < qq14) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ qq14 _ _ _ _ (@Cash.Proof.normAtom ℝ _ qq14) (@Cash.Proof.normNeg ℝ _ _ _ _
                                  (@Cash.Proof.normZero ℝ qq2) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) qq11
                                let qq18 := Cash.Proof.pre qq12 1 Cash.Proof.eps
                                have qq19 := @Cash.Proof.cLeaf ℝ qq2 qq18 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                have qq20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ qq12 _ _ _ (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.normAtom ℝ _ qq12) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl)) qq19
                                have qq21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq2) qq20 (@Cash.Proof.azl ℝ _ _)
                                have qq23 := fun (qq17 : qq13 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq21 qq17
                                have qq24 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq2 qq13))
                                let qq26 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq18
                                have qq27 := @Cash.Proof.cLeaf ℝ qq2 qq18 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                have qq28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq2 qq18) rfl
                                have qq29 := Cash.Proof.hmul _ _ _ _ _ qq10 (@Cash.Proof.hpos ℝ qq2 (⟨2, 0, 0⟩) rfl) qq28
                                have qq31 := fun (qq25 : Cash.Proof.Holds Cash.Proof.Kind.ge qq26) => have qq30 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq25 qq29 qq27 :); (Cash.Proof.hfalse qq30 :)
                                have qq32 := Or.resolve_right (Or.imp qq16 qq23 (And.left qq24)) qq31
                                let qq33 := Cash.Proof.pre qq14 1 Cash.Proof.eps
                                have qq34 := Cash.Proof.preL qq12 _ _ _ 1 (@Cash.Proof.epsL ℝ qq2 qq33)
                                have qq35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq34 (@Eq.refl Bool true)
                                let qq36 := Cash.Proof.pre qq12 1 qq33
                                have qq37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq2 qq36) (@Eq.refl Bool true)
                                have qq38 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq10 qq32 qq35) (@Cash.Proof.hpos ℝ qq2 (⟨2, 0, 0⟩) rfl) qq37
                                have qq41 := fun (qq39 : qq13 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq21 qq39
                                have qq43 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq34 rfl
                                have qq44 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq2 qq18) rfl
                                have qq45 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq2 2) (@Cash.Proof.normAtom ℝ qq2 qq12) qq44
                                have qq46 := Cash.Proof.normMul _ _ _ _ _ qq45 (@Cash.Proof.normAtom ℝ qq2 qq14) qq43
                                have qq47 := @Cash.Proof.cLeaf ℝ qq2 qq36 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                have qq48 := @Cash.Proof.normNeg ℝ _ (qq13 * qq14) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq36) (Cash.Proof.leaf ⟨0, 2, 0⟩ qq36) qq46 qq47
                                have qq49 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq2) qq48 (@Cash.Proof.aj ℝ _ _ _)
                                have qq51 := fun (qq42 : qq13 * qq14 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq49 qq42
                                have qq54 := fun (qq52 : Cash.Proof.Holds Cash.Proof.Kind.eq qq26) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ qq26 _ _ qq52 qq29 qq27)
                                have qq55 := Or.resolve_left (Or.imp qq41 qq51 (And.right (And.right qq24))) qq54
                                have qq56 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                have qq57 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ qq2) (@Cash.Proof.normOne ℝ qq2) qq56
                                have qq58 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have qq59 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ qq57 qq58
                                have qq60 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast (k e)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                have qq61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (Nat.cast (k e))) qq59 qq60
                                have qq62 := @Cash.Proof.sendGap ℝ qq2 ℕ (Cash.embeddingNat ℝ) 0 (k e) rfl (And.left (hk e))
                                have qq63 := Cash.Proof.hadd _ _ _ _ _ qq55 (Cash.Proof.certify _ _ _ _ qq61 qq62) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ qq58 (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.azl ℝ _ _))
                                have qq64 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq38 qq63 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ qq47 (@Cash.Proof.azl ℝ _ _))
                                have qq65 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (log 2)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ qq2)
                                  (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) log2pos
                                have qq66 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ qq64 qq65 qq5
                                have qq68 := fun (qq1 : ¬0 < k' e) => have qq9 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq8 (Cash.Proof.negLT _ _ _ qq1) :); have qq67 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq9 qq66
                                  (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) :); (Cash.Proof.hfalse qq67 :)
                                exact Classical.byContradiction qq68)
    let t := ∑ e, y e / k' e
    have yp e : 0 ≤ y e := hlo e
    have tp : 0 ≤ t := Finset.sum_nonneg (fun e _ => div_nonneg (yp e) (kp e).le)
    calc
      _ ≤ P.cold.Q (t • lot (Y.place ℂ P.inc)) := by
        apply P.cold.mono (net_nn ℂ _ hlo) (smul_nonneg tp (lot_nn _))
        intro z
        rw [value_net, map_smul,bill_lot, Pattern.value_place, smul_eq_mul,
          show t = ∑ e, y e / k' e from rfl, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro e _
        have h : (A e).cost (z.pull P.inc) ≤ Y.cost (z.pull P.inc) :=
          Pattern.le_group ..
        simp only [A,Pattern.cost_line,QPrice.pull_dist] at h
        change _ * k' e ≤ _ at h
        (set_option backward.isDefEq.respectTransparency false in
         let qq2 := QPrice.dist z (P.inc e.1) (P.inc e.2)
         let qq3 := Pattern.cost Y (QPrice.pull z P.inc)
         let qq5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
         let qq6 := Cash.Proof.pre (k' e) 1 Cash.Proof.eps
         have qq7 := @Cash.Proof.cLeaf ℝ qq5 qq6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq5 (k' e)) qq7
         let qq9 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq6
         have qq10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq5) qq8 (@Cash.Proof.azl ℝ qq5 qq9)
         have qq12 := fun (qq4 : k' e = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq10 qq4
         let qq14 := (k' e)⁻¹
         let qq15 := Cash.Proof.pre qq14 1 Cash.Proof.eps
         have qq16 := Cash.Proof.preL (k' e) _ _ _ 1 (@Cash.Proof.epsL ℝ qq5 qq15)
         have qq17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq16 rfl
         have qq18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 (k' e)) (@Cash.Proof.normAtom ℝ qq5 qq14) qq17
         have qq19 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (k' e) 1 qq15) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq5) (Cash.Proof.normNeg _ _ _ qq18 qq19) (@Cash.Proof.aj ℝ _ _ _)
         have qq22 := fun (qq13 : k' e * qq14 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq20 qq13
         have qq23 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq5 (k' e)))
         have qq25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq5) (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
         have qq26 := @Cash.Proof.azr ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq6)
         have qq27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 (k' e)) qq25 qq26
         have qq28 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq27 (kp e)
         have qq29 := @Cash.Proof.cLeaf ℝ qq5 qq6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq31 := fun (qq24 : Cash.Proof.Holds Cash.Proof.Kind.eq qq9) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq24 qq28 qq29)
         have qq32 := Or.resolve_left (Or.imp qq12 qq22 (And.right (And.right qq23))) qq31
         let qq33 := Cash.Proof.pre qq3 1 Cash.Proof.eps
         have qq34 := Cash.Proof.preB qq14 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq5 qq33)
         have qq35 := Cash.Proof.preR (y e) _ _ _ 1 (Cash.Proof.preL (k' e) _ _ _ 1 qq34)
         have qq36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq35 rfl
         let qq37 := Cash.Proof.pre qq14 1 qq33
         let qq38 := Cash.Proof.pre (y e) 1 qq37
         have qq39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 qq38) (@Eq.refl Bool true)
         let qq40 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq38
         let qq41 := Cash.Proof.pre (y e) 1 (Cash.Proof.pre (k' e) 1 (Cash.Proof.pre qq14 2 qq33))
         let qq42 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq41
         have qq43 := Cash.Proof.mulL _ _ _ _ _ _ qq39 qq36 (@Cash.Proof.ajs ℝ qq5 qq40 qq42)
         have qq44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq41) (@Eq.refl Bool true)
         have qq45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq38) (@Eq.refl Bool true)
         let qq46 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq38
         have qq47 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq41) qq46
         have qq48 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ qq32 qq43) (Cash.Proof.mulL _ _ _ _ _ _ qq44 qq45 qq47)
         let qq49 := Cash.Proof.pre qq2 1 Cash.Proof.eps
         have qq50 := Cash.Proof.preL qq14 _ _ _ 1 (@Cash.Proof.epsL ℝ qq5 qq49)
         have qq51 := Cash.Proof.preR (y e) _ _ _ 1 (Cash.Proof.preL (k' e) _ _ _ 1 qq50)
         have qq52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq51 rfl
         have qq53 := Cash.Proof.mulR _ _ _ _ _ _ qq36 qq52 (@Cash.Proof.ajs ℝ _ qq42 _)
         let qq54 := Cash.Proof.pre (y e) 1 qq49
         have qq55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq5 qq54) (@Eq.refl Bool true)
         let qq56 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq54
         have qq57 := Cash.Proof.mulR _ _ _ _ _ _ qq39 qq55 (@Cash.Proof.aj ℝ qq5 qq40 qq56)
         let qq58 := Cash.Proof.pre (y e) 1 (Cash.Proof.pre (k' e) 1 (Cash.Proof.pre qq14 1 qq49))
         have qq59 := @Cash.Proof.ajs ℝ qq5 (Cash.Proof.node qq40 qq56) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq58) qq42)
         have qq60 := Cash.Proof.heqMul _ _ _ qq32 (Cash.Proof.mulL _ _ _ _ _ _ qq57 qq53 qq59)
         have qq61 := @Cash.Proof.azr ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (y e) 1 Cash.Proof.eps))
         have qq62 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 (y e)) qq25 qq61
         have qq63 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq62 (yp e)
         have qq65 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq5) (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
         have qq66 := @Cash.Proof.azr ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq15)
         have qq67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq14) qq65 qq66
         have qq69 := fun (qq64 : 0 < qq14) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq67 qq64
         have qq72 := fun (qq70 : k' e ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq10 qq70
         have qq75 := fun (qq73 : Cash.Proof.Holds Cash.Proof.Kind.ge qq9) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq73 qq28 qq29)
         have qq76 := Or.resolve_right (Or.imp qq69 qq72 (And.left qq23)) qq75
         have qq77 := Cash.Proof.preL (y e) _ _ _ 1 (@Cash.Proof.epsL ℝ qq5 qq15)
         have qq78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq77 rfl
         have qq79 := @Cash.Proof.preR ℝ _ (k' e) qq49 Cash.Proof.eps qq49 1 (@Cash.Proof.epsR ℝ qq5 qq49)
         have qq80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq79 (@Eq.refl Bool true)
         have qq81 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq2) (@Cash.Proof.normAtom ℝ qq5 (k' e)) qq80
         have qq82 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (k' e) 1 qq49) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq83 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq3) (Cash.Proof.normNeg _ _ _ qq81 qq82) (@Cash.Proof.ajs ℝ _ _ _)
         have qq84 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq83 h
         have qq85 := Cash.Proof.preL qq14 _ _ _ 1 (@Cash.Proof.epsL ℝ qq5 qq33)
         have qq86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ (y e) qq15 qq33 qq37 1 qq85) (@Eq.refl Bool true)
         have qq87 := Cash.Proof.preL (y e) _ _ _ 1 (Cash.Proof.preR (k' e) _ _ _ 1 qq50)
         have qq88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq87 (@Eq.refl Bool true)
         have qq89 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq58) qq40
         have qq90 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq63 qq76 qq78) qq84 (Cash.Proof.mulR _ _ _ _ _ _ qq88 qq86 qq89)
         have qq91 := @Cash.Proof.cLeaf ℝ qq5 qq38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq92 := Cash.Proof.normMul _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.div_rule ℝ _ _ _) (@Cash.Proof.normMul ℝ _ _ qq14 _ _ _ (@Cash.Proof.normAtom ℝ qq5 (y e)) (@Cash.Proof.normAtom ℝ qq5 qq14) qq78))
           (@Cash.Proof.normAtom ℝ qq5 qq3) qq86
         have qq93 := Cash.Proof.preL (y e) _ _ _ 1 (@Cash.Proof.epsL ℝ qq5 qq49)
         have qq94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq93 (@Eq.refl Bool true)
         let qq95 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq54
         have qq96 := @Cash.Proof.normMul ℝ _ (y e) qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (y e) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq49) qq95 (@Cash.Proof.normAtom ℝ qq5 (y e)) (@Cash.Proof.normAtom ℝ qq5 qq2) qq94
         have qq97 := Cash.Proof.normSub _ _ _ _ _ qq96 (Cash.Proof.normNeg _ _ _ qq92 qq91) (@Cash.Proof.ajs ℝ qq5 qq95 qq46)
         have qq102 := fun (qq1 : ¬y e * qq2 ≤ y e / k' e * qq3) => have qq98 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq97 (@Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq99 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq90 qq98
           (@Cash.Proof.left1 ℝ _ _ qq40 _ qq95 _ (@Cash.Proof.right0 ℝ _ qq46 qq95 qq40 _ qq95 qq91 (@Cash.Proof.azl ℝ _ qq95)) (@Cash.Proof.aj ℝ _ _ qq95)) :); have qq100 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq60 qq99
           (@Cash.Proof.both ℝ _ _ _ _ qq95 qq42 qq40 _ (@Cash.Proof.left0 ℝ _ _ qq42 _ _ qq42 (@Cash.Proof.cLeaf ℝ _ qq58 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ qq42)) (@Cash.Proof.left1 ℝ _ qq40 qq56 qq95 _ qq40
           (@Cash.Proof.cLeaf ℝ _ qq54 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ qq40)) (@Cash.Proof.aj ℝ _ qq42 qq40)) :); have qq101 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq48 qq100
           (@Cash.Proof.both ℝ _ _ qq46 qq42 qq40 _ _ _ (@Cash.Proof.cLeaf ℝ _ qq41 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ qq38 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)) :); (Cash.Proof.hfalse qq101 :)
         exact Classical.byContradiction qq102)
      _ ≤ m * t := by
        rw [← eY, ← ePm]; exact P.cold.Q_pattern rfl tp
      _ ≤ ∑ e, (y e * d e.1 e.2 + 2*η) := by
        unfold t
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro e _
        have h : m ≤ (d e.1 e.2 + η) * k' e := (hk e).2.2
        (set_option backward.isDefEq.respectTransparency false in
         let qq2 := d e.1 e.2
         have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
         let qq4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
         let qq5 := Cash.Proof.pre (y e) 1 Cash.Proof.eps
         have qq6 := @Cash.Proof.cLeaf ℝ qq4 qq5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 (y e)) qq6
         have qq8 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq5)
         have qq9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ qq4 2) qq7 qq8
         have qq10 := @Cash.Proof.certify _ qq4 Cash.Proof.Kind.ge _ _ _ qq9 (hhi e)
         have qq11 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
         have qq12 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq5) rfl
         have qq13 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq5)
         have qq14 := Cash.Proof.hmul _ _ _ _ _ qq10 (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq11 qq12 qq13)
         have qq15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq4) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
         let qq16 := Cash.Proof.pre η 1 Cash.Proof.eps
         have qq17 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq16)
         have qq18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 η) qq15 qq17
         have qq19 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq18 hη
         have qq20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq16) rfl
         have qq21 := Cash.Proof.preL (y e) _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq16)
         have qq22 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) qq21 rfl
         have qq23 := Cash.Proof.mulL _ _ _ _ _ _ qq20 qq22 (@Cash.Proof.aj ℝ _ _ _)
         have qq24 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ qq14 qq19 qq23
         let qq25 := Cash.Proof.pre (k' e)⁻¹ 1 Cash.Proof.eps
         have qq26 := Cash.Proof.preL (y e) _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq25)
         have qq27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq26 rfl
         have qq28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (y e)) (@Cash.Proof.normAtom ℝ qq4 ((k' e)⁻¹)) qq27
         have qq29 := Eq.trans (@Cash.Rules.div_rule ℝ qq4 (y e) (k' e)) qq28
         have qq30 := Cash.Proof.preL m _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq25)
         have qq31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (y e) _ _ _ 1 qq30) rfl
         have qq32 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 m) qq29 qq31
         have qq33 := @Cash.Proof.epsL ℝ qq4 (Cash.Proof.pre qq2 1 Cash.Proof.eps)
         have qq34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (y e) _ _ _ 1 qq33) rfl
         have qq35 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (y e)) (@Cash.Proof.normAtom ℝ qq4 qq2) qq34
         have qq36 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq16) rfl
         have qq37 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq4 2) (@Cash.Proof.normAtom ℝ qq4 η) qq36
         have qq38 := Cash.Proof.normAdd _ _ _ _ _ qq35 qq37 (@Cash.Proof.ajs ℝ _ _ _)
         have qq39 := @Cash.Proof.cLeaf ℝ qq4 qq16 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
         let qq40 := Cash.Proof.pre (y e) 1 (Cash.Proof.pre qq2 1 Cash.Proof.eps)
         have qq41 := @Cash.Proof.cLeaf ℝ qq4 qq40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq42 := Cash.Proof.both _ _ _ _ _ _ _ qq39 qq41 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
         have qq43 := Cash.Proof.normSub _ _ _ _ _ qq32 (Cash.Proof.normNeg _ _ _ qq38 qq42) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
         have qq45 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq40) (@Eq.refl Bool true)
         have qq46 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq16) rfl
         let qq47 := Cash.Proof.pre (y e) 1 (Cash.Proof.pre m 1 qq25)
         have qq48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq47) (@Eq.refl Bool true)
         let qq49 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq47
         let qq50 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq16
         have qq51 := Cash.Proof.mulL _ _ _ _ _ _ qq48 qq46 (@Cash.Proof.aj ℝ qq4 qq49 qq50)
         let qq52 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq40
         have qq53 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.node qq49 qq50) qq52
         let qq55 := Cash.Proof.pre (k' e) 1 Cash.Proof.eps
         have qq56 := Cash.Proof.preL η _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq55)
         have qq57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq56 rfl
         have qq58 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq55)
         have qq59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq58 rfl
         have qq60 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre η 1 qq55)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 1 qq55))
         have qq61 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ qq2 η _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) (@Cash.Proof.normAtom ℝ qq4 η) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ qq4 (k' e))
           (Cash.Proof.mulL _ _ _ _ _ _ qq57 qq59 qq60)
         have qq62 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre m 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq63 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 m) qq62
         have qq64 := Cash.Proof.normSub _ _ _ _ _ qq61 qq63 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
         have qq65 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq64 h
         have qq66 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq5)
         have qq67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (y e)) qq15 qq66
         have qq68 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq67 (yp e)
         have qq70 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq4) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
         have qq71 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq25)
         have qq72 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 ((k' e)⁻¹)) qq70 qq71
         have qq74 := fun (qq69 : 0 < (k' e)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq72 qq69
         have qq76 := @Cash.Proof.cLeaf ℝ qq4 qq55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq77 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 (k' e)) qq76
         let qq78 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq55
         have qq79 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq4) qq77 (@Cash.Proof.azl ℝ qq4 qq78)
         have qq81 := fun (qq75 : k' e ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq79 qq75
         have qq82 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq4 (k' e)))
         have qq84 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq55)
         have qq85 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (k' e)) qq15 qq84
         have qq86 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq85 (kp e)
         have qq87 := @Cash.Proof.cLeaf ℝ qq4 qq55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq89 := fun (qq83 : Cash.Proof.Holds Cash.Proof.Kind.ge qq78) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq83 qq86 qq87)
         have qq90 := Or.resolve_right (Or.imp qq74 qq81 (And.left qq82)) qq89
         have qq91 := Cash.Proof.preL (k' e) _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq25)
         have qq92 := Cash.Proof.preR (y e) _ _ _ 1 (Cash.Proof.preL qq2 _ _ _ 1 qq91)
         have qq93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq92 (@Eq.refl Bool true)
         have qq94 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (y e) _ _ _ 1 qq30) rfl
         have qq95 := Cash.Proof.preR (y e) _ _ _ 1 (Cash.Proof.preL η _ _ _ 1 qq91)
         have qq96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq95 (@Eq.refl Bool true)
         let qq97 := Cash.Proof.pre (k' e) 1 qq25
         let qq98 := Cash.Proof.pre (y e) 1 (Cash.Proof.pre η 1 qq97)
         have qq99 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq98) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq47)
         have qq100 := Cash.Proof.mulL _ _ _ _ _ _ qq93 (Cash.Proof.mulL _ _ _ _ _ _ qq96 qq94 qq99) (@Cash.Proof.ajs ℝ _ _ _)
         have qq101 := Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ qq65 (Cash.Proof.hmul _ _ _ _ _ qq68 qq90 qq27) qq100
         have qq102 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq47) rfl
         have qq103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq98) (@Eq.refl Bool true)
         let qq104 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq47
         let qq105 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq98
         have qq106 := Cash.Proof.mulL _ _ _ _ _ _ qq102 qq103 (@Cash.Proof.aj ℝ qq4 qq104 qq105)
         let qq107 := Cash.Proof.pre (y e) 1 (Cash.Proof.pre qq2 1 qq97)
         have qq108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq107) (@Eq.refl Bool true)
         let qq109 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq107
         have qq110 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.node qq104 qq105) qq109
         have qq111 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ qq101 (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq106 qq108 qq110)
         have qq112 := @Cash.Proof.cLeaf ℝ qq4 qq47 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
         let qq113 := Cash.Proof.node qq50 qq105
         have qq114 := Cash.Proof.both _ _ _ _ _ _ _ qq112 (@Cash.Proof.aj ℝ qq4 qq50 qq105) (@Cash.Proof.azl ℝ qq4 qq113)
         have qq115 := Cash.Proof.right0 _ _ _ _ _ qq114 (@Cash.Proof.aj ℝ qq4 qq113 qq109)
         let qq116 := Cash.Proof.node qq113 qq109
         have qq117 := Cash.Proof.left0 _ _ _ _ _ qq115 (@Cash.Proof.aj ℝ qq4 qq116 qq52)
         have qq121 := fun (qq119 : k' e = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq79 qq119
         have qq123 := @Cash.Proof.cLeaf ℝ qq4 qq97 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq91 rfl
         have qq125 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (k' e)) (@Cash.Proof.normAtom ℝ qq4 ((k' e)⁻¹)) qq124
         have qq126 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq97)
         have qq127 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq4) (Cash.Proof.normNeg _ _ _ qq125 qq123) qq126
         have qq129 := fun (qq122 : k' e * (k' e)⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq127 qq122
         have qq132 := fun (qq130 : Cash.Proof.Holds Cash.Proof.Kind.eq qq78) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq130 qq86 qq87)
         have qq133 := Or.resolve_left (Or.imp qq121 qq129 (And.right (And.right qq82))) qq132
         have qq134 := Cash.Proof.preR qq2 _ _ _ 1 (@Cash.Proof.epsR ℝ qq4 qq97)
         have qq135 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (y e) _ _ _ 1 qq134) (@Eq.refl Bool true)
         have qq136 := Cash.Proof.preR η _ _ _ 1 (@Cash.Proof.epsR ℝ qq4 qq97)
         have qq137 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (y e) _ _ _ 1 qq136) (@Eq.refl Bool true)
         let qq138 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq107
         let qq139 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq98
         have qq140 := Cash.Proof.mulR _ _ _ _ _ _ qq135 qq137 (@Cash.Proof.ajs ℝ qq4 qq138 qq139)
         have qq141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq40) (@Eq.refl Bool true)
         let qq142 := Cash.Proof.pre (y e) 1 qq16
         have qq143 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq142) rfl
         let qq144 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq40
         have qq145 := @Cash.Proof.aj ℝ qq4 qq144 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq142)
         have qq146 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.node qq144 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq142)) (Cash.Proof.node qq139 qq138)
         have qq147 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ qq141 qq143 qq145) qq140 qq146
         have qq148 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq98) rfl
         have qq149 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq107) rfl
         let qq150 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq98
         let qq151 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq107
         have qq152 := Cash.Proof.mulL _ _ _ _ _ _ qq148 qq149 (@Cash.Proof.aj ℝ qq4 qq150 qq151)
         have qq153 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq40) rfl
         have qq154 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq142) rfl
         let qq155 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq40
         let qq156 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq142
         have qq157 := Cash.Proof.mulL _ _ _ _ _ _ qq153 qq154 (@Cash.Proof.aj ℝ qq4 qq155 qq156)
         let qq158 := Cash.Proof.node qq150 qq151
         let qq159 := Cash.Proof.node qq155 qq156
         have qq160 := Cash.Proof.mulL _ _ _ _ _ _ qq152 qq157 (@Cash.Proof.aj ℝ qq4 qq158 qq159)
         have qq161 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ qq133 qq147) qq160
         have qq162 := @Cash.Proof.cLeaf ℝ qq4 qq98 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
         have qq163 := @Cash.Proof.left1 ℝ _ qq50 qq105 qq150 Cash.Proof.z qq50 qq162 (@Cash.Proof.azr ℝ qq4 qq50)
         have qq164 := @Cash.Proof.cLeaf ℝ qq4 qq107 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
         have qq165 := @Cash.Proof.both ℝ _ qq113 qq109 qq150 qq151 qq50 Cash.Proof.z qq50 qq163 qq164 (@Cash.Proof.azr ℝ qq4 qq50)
         have qq166 := @Cash.Proof.cLeaf ℝ qq4 qq40 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
         have qq167 := @Cash.Proof.right0 ℝ _ qq155 qq156 qq52 Cash.Proof.z qq156 qq166 (@Cash.Proof.azl ℝ qq4 qq156)
         have qq168 := @Cash.Proof.both ℝ _ qq116 qq52 qq158 qq159 qq50 qq156 (Cash.Proof.node qq50 qq156) qq165 qq167 (@Cash.Proof.aj ℝ qq4 qq50 qq156)
         have qq171 := fun (qq1 : ¬m * (y e / k' e) ≤ y e * qq2 + 2 * η) => have qq44 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq43 (@Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq54 := (Cash.Proof.hmul _ _ _ _ _ qq44
           (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq51 qq45 qq53) :); have qq118 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq54 qq111 qq117 :);
           have qq169 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq118 qq161 qq168 :); have qq170 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq24 qq169 (@Cash.Proof.both ℝ _ _ _ qq50 qq156 _ _ _
           (@Cash.Proof.cLeaf ℝ _ qq16 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ qq142 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) :); (Cash.Proof.hfalse qq170 :)
         exact Classical.byContradiction qq171)
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        (set_option backward.isDefEq.respectTransparency false in
         rename_i qqi1 _ _ _
         let qq2 := ∑ x, y x * d x.1 x.2
         let qq3 : ℝ := Nat.cast (Fintype.card (V × V))
         have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
         let qq5 := qq2 + qq3 * (2 * η)
         let qq6 := qq2 + δ
         let qq8 : ℝ := 2 * Nat.cast (Fintype.card (V × V))
         let qq9 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
         let qq10 := Cash.Proof.pre qq3 1 Cash.Proof.eps
         have qq11 := @Cash.Proof.cLeaf ℝ qq9 qq10 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
         have qq12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ qq3 _ _ _ (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.normAtom ℝ _ qq3) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl)) qq11
         have qq13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq9) qq12 (@Cash.Proof.azl ℝ _ _)
         have qq15 := fun (qq7 : qq8 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq13 qq7
         let qq17 := qq8⁻¹
         have qq18 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq9 qq10) rfl
         have qq19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq9 2) (@Cash.Proof.normAtom ℝ qq9 qq3) qq18
         let qq20 := Cash.Proof.pre qq17 1 Cash.Proof.eps
         have qq21 := Cash.Proof.preL qq3 _ _ _ 1 (@Cash.Proof.epsL ℝ qq9 qq20)
         have qq22 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq21 (@Eq.refl Bool true)
         have qq23 := Cash.Proof.normMul _ _ _ _ _ qq19 (@Cash.Proof.normAtom ℝ qq9 qq17) qq22
         have qq24 := @Cash.Proof.cLeaf ℝ qq9 (Cash.Proof.pre qq3 1 qq20) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
         have qq25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq9) (Cash.Proof.normNeg _ _ _ qq23 qq24) (@Cash.Proof.aj ℝ _ _ _)
         have qq27 := fun (qq16 : qq8 * qq17 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq25 qq16
         have qq28 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq9 qq8))
         have qq30 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ qq3 _ _ _ _ (@Cash.Proof.normAtom ℝ qq9 qq3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ qq9) (@Cash.Proof.azl ℝ _ _))
           (@Cash.Proof.azr ℝ _ _)) hc
         have qq31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq9 qq10) rfl
         have qq32 := Cash.Proof.hmul _ _ _ _ _ qq30 (@Cash.Proof.hpos ℝ qq9 (⟨2, 0, 0⟩) rfl) qq31
         have qq33 := @Cash.Proof.cLeaf ℝ qq9 qq10 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq35 := fun (qq29 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 2, 0⟩ qq10)) => have qq34 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq29 qq32 qq33 :); (Cash.Proof.hfalse qq34 :)
         have qq36 := Or.resolve_left (Or.imp qq15 qq27 (And.right (And.right qq28))) qq35
         let qq37 := Cash.Proof.pre δ 1 Cash.Proof.eps
         have qq38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq9 qq37) rfl
         have qq39 := @Cash.Proof.preR ℝ _ δ qq20 Cash.Proof.eps qq20 1 (@Cash.Proof.epsR ℝ qq9 qq20)
         let qq40 := Cash.Proof.pre δ 1 qq20
         have qq41 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.preL ℝ _ qq3 qq20 qq37 qq40 1 qq39) (@Eq.refl Bool true)
         have qq42 := Cash.Proof.mulL _ _ _ _ _ _ qq38 qq41 (@Cash.Proof.aj ℝ _ _ _)
         have qq44 := Cash.Proof.preL δ _ _ _ 1 (@Cash.Proof.epsL ℝ qq9 qq20)
         have qq45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq44 rfl
         let qq46 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq37
         let qq47 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq40
         have qq48 := @Cash.Proof.normMul ℝ _ δ qq17 qq46 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq20) qq47 (@Cash.Proof.normAtom ℝ qq9 δ) (@Cash.Proof.normAtom ℝ qq9 qq17) qq45
         have qq49 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq9 qq40) (@Eq.refl Bool true)
         have qq50 := @Cash.Proof.normMul ℝ _ 2 (δ / qq8) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) qq47 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq40) (@Cash.Proof.normNat ℝ qq9 2) (Eq.trans (@Cash.Rules.div_rule ℝ qq9 δ qq8) qq48) qq49
         have qq51 := Cash.Proof.preL qq3 _ _ _ 1 (@Cash.Proof.epsL ℝ qq9 qq40)
         have qq52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) qq51 rfl
         have qq53 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq9 qq3) qq50 qq52
         have qq54 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq9 qq2) qq53 (@Cash.Proof.ajs ℝ _ _ _)
         let qq55 := Cash.Proof.pre qq3 1 qq40
         have qq56 := @Cash.Proof.cLeaf ℝ qq9 qq55 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
         have qq57 := @Cash.Proof.cLeaf ℝ qq9 (Cash.Proof.pre qq2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq58 := Cash.Proof.both _ _ _ _ _ _ _ qq56 qq57 (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)
         have qq59 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ qq2 δ _ _ _ (@Cash.Proof.normAtom ℝ _ qq2) (@Cash.Proof.normAtom ℝ _ δ) (@Cash.Proof.ajs ℝ _ _ _)) (Cash.Proof.normNeg _ _ _ qq54 qq58)
           (@Cash.Proof.left1 ℝ _ qq46 _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ qq57 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ qq46 _))
         have qq60 := fun (qq43 : Cash.Proof.cmp Cash.Proof.Kind.gt qq5 qq6) => Cash.Proof.certify _ _ _ _ qq59 qq43
         have qq62 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq9 qq2) (@Cash.Proof.normAtom ℝ qq9 δ) (@Cash.Proof.ajs ℝ _ _ qq46)
         have qq63 := @Cash.Proof.cLeaf ℝ qq9 qq37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq64 := Cash.Proof.both _ _ _ _ _ _ _ qq63 qq57 (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)
         let qq65 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq55
         have qq66 := Cash.Proof.left1 _ _ _ _ _ qq57 (@Cash.Proof.azr ℝ qq9 qq65)
         let qq67 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq37
         have qq68 := Cash.Proof.right1 _ _ _ _ _ qq66 (@Cash.Proof.aj ℝ qq9 qq67 qq65)
         have qq69 := Cash.Proof.normSub _ _ _ _ _ qq54 (Cash.Proof.normNeg _ _ _ qq62 qq64) qq68
         have qq70 := fun (qq61 : Cash.Proof.cmp Cash.Proof.Kind.gt qq6 qq5) => Cash.Proof.certify _ _ _ _ qq69 qq61
         let qq72 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq55
         have qq73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq9 qq37) rfl
         have qq74 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq9 qq55) (@Eq.refl Bool true)
         have qq75 := @Cash.Proof.mulL ℝ _ qq46 qq72 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq67 qq65 (Cash.Proof.node qq67 qq65) qq73 qq74 (@Cash.Proof.aj ℝ qq9 qq67 qq65)
         have qq76 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ qq36 qq42) qq75
         have qq77 := @Cash.Proof.cLeaf ℝ qq9 qq55 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq78 := Cash.Proof.both _ _ _ _ _ _ _ qq63 qq77 (@Cash.Proof.azl ℝ qq9 Cash.Proof.z)
         have qq80 := fun (qq71 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node qq46 qq72)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq71 qq76 qq78)
         have qq83 := fun (qq1 : ¬qq5 = qq6) => have qq81 := (Or.resolve_left (Or.imp qq60 qq70 (Cash.Proof.neCases _ _ _ qq1)) qq80 :); have qq82 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq36 qq42) qq81 qq78 :);
           (Cash.Proof.hfalse qq82 :)
         exact Classical.byContradiction qq83)

  · have e : r*m = ∑ e : V × V, d e.1 e.2 := by rw [em]; (set_option backward.isDefEq.respectTransparency false in
                                                          rename_i qqi1 _ _ _
                                                          have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                          let qq3 := Nat.cast n * log 2
                                                          let qq4 := ∑ e : V × V, d e.1 e.2
                                                          let qq5 := r * (qq3 * qq4)
                                                          let qq7 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                          have qq8 := @Cash.Proof.epsL ℝ qq7 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
                                                          have qq9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast n) _ _ _ 1 qq8) rfl
                                                          have qq10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 (Nat.cast n)) (@Cash.Proof.normAtom ℝ qq7 (log 2)) qq9
                                                          let qq11 := Cash.Proof.pre (Nat.cast n) 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
                                                          have qq12 := @Cash.Proof.cLeaf ℝ qq7 qq11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have qq13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq7) (Cash.Proof.normNeg _ _ _ qq10 qq12) (@Cash.Proof.azl ℝ _ _)
                                                          have qq15 := fun (qq6 : qq3 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq13 qq6
                                                          let qq17 := qq3⁻¹
                                                          let qq18 := Cash.Proof.pre qq17 1 Cash.Proof.eps
                                                          have qq19 := Cash.Proof.preL (log 2) _ _ _ 1 (@Cash.Proof.epsL ℝ qq7 qq18)
                                                          have qq20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast n) _ _ _ 1 qq19) (@Eq.refl Bool true)
                                                          have qq21 := Cash.Proof.normMul _ _ _ _ _ qq10 (@Cash.Proof.invOther ℝ _ qq3 qq3 _ _ qq10 qq10 (@Cash.Proof.normAtom ℝ _ _)) qq20
                                                          have qq22 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Nat.cast n) 1 (Cash.Proof.pre (log 2) 1 qq18)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have qq23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq7) (Cash.Proof.normNeg _ _ _ qq21 qq22) (@Cash.Proof.aj ℝ _ _ _)
                                                          have qq25 := fun (qq16 : qq3 * qq3⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq23 qq16
                                                          have qq26 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq7 qq3))
                                                          have qq28 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                          have qq29 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ qq7) (@Cash.Proof.normOne ℝ qq7) qq28
                                                          have qq30 := @Cash.Proof.cLeaf ℝ qq7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have qq31 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ qq29 qq30
                                                          have qq32 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                          have qq33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 (Nat.cast n)) qq31 qq32
                                                          have qq34 := @Cash.Proof.sendGap ℝ qq7 ℕ (Cash.embeddingNat ℝ) 0 n rfl hn
                                                          have qq35 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                                                          have qq36 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ qq33 qq34) (Cash.Proof.right0 _ _ _ _ _ qq30 qq35)
                                                          have qq37 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 (log 2)) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                            (@Cash.Proof.normZero ℝ qq7) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) log2pos
                                                          have qq38 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ qq36 qq37 qq9
                                                          have qq39 := @Cash.Proof.cLeaf ℝ qq7 qq11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have qq41 := fun (qq27 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ qq11)) => have qq40 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq27 qq38 qq39 :);
                                                            (Cash.Proof.hfalse qq40 :)
                                                          have qq42 := Or.resolve_left (Or.imp qq15 qq25 (And.right (And.right qq26))) qq41
                                                          let qq43 := Cash.Proof.pre qq4 1 Cash.Proof.eps
                                                          have qq44 := Cash.Proof.preL qq17 _ _ _ 1 (@Cash.Proof.epsL ℝ qq7 qq43)
                                                          have qq45 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (Cash.Proof.preL (log 2) _ _ _ 1 qq44)
                                                          have qq46 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq45 rfl
                                                          have qq47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 qq43) rfl
                                                          let qq48 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq43
                                                          let qq49 := Cash.Proof.pre (Nat.cast n) 1 (Cash.Proof.pre (log 2) 1 (Cash.Proof.pre qq17 1 qq43))
                                                          let qq50 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq49
                                                          have qq51 := Cash.Proof.mulL _ _ _ _ _ _ qq47 qq46 (@Cash.Proof.ajs ℝ qq7 qq48 qq50)
                                                          have qq53 := Cash.Proof.preL (log 2) _ _ _ 1 (@Cash.Proof.epsL ℝ qq7 qq43)
                                                          have qq54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast n) _ _ _ 1 qq53) (@Eq.refl Bool true)
                                                          have qq55 := Cash.Proof.normMul _ _ _ _ _ qq10 (@Cash.Proof.normAtom ℝ qq7 qq4) qq54
                                                          have qq56 := Cash.Proof.preR (Nat.cast n) _ _ _ 1 (Cash.Proof.preR (log 2) _ _ _ 1 qq44)
                                                          have qq57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq56 (@Eq.refl Bool true)
                                                          have qq58 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq17) qq55 qq57
                                                          have qq59 := @Cash.Proof.cLeaf ℝ qq7 qq49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          let qq60 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq49
                                                          have qq61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq4) (@Cash.Proof.normNeg ℝ _ qq5 qq60 qq50 qq58 qq59) (@Cash.Proof.ajs ℝ qq7 qq48 qq50)
                                                          have qq62 := fun (qq52 : Cash.Proof.cmp Cash.Proof.Kind.gt qq5 qq4) => Cash.Proof.certify _ _ _ _ qq61 qq52
                                                          have qq64 := @Cash.Proof.cLeaf ℝ qq7 qq43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have qq65 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq4) qq64
                                                          let qq66 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq43
                                                          have qq67 := Cash.Proof.normSub _ _ _ _ _ qq58 qq65 (@Cash.Proof.aj ℝ qq7 qq60 qq66)
                                                          have qq68 := fun (qq63 : Cash.Proof.cmp Cash.Proof.Kind.gt qq4 qq5) => Cash.Proof.certify _ _ _ _ qq67 qq63
                                                          let qq70 := Cash.Proof.node qq50 qq48
                                                          have qq71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq49) (@Eq.refl Bool true)
                                                          have qq72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq43) rfl
                                                          have qq73 := @Cash.Proof.mulL ℝ _ qq50 qq48 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq60 qq66 (Cash.Proof.node qq60 qq66) qq71 qq72 (@Cash.Proof.aj ℝ qq7 qq60 qq66)
                                                          have qq74 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ qq42 qq51) qq73
                                                          have qq75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq49) rfl
                                                          have qq76 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq43) rfl
                                                          have qq77 := @Cash.Proof.mulL ℝ _ qq60 qq66 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq50 qq48 qq70 qq75 qq76 (@Cash.Proof.aj ℝ qq7 qq50 qq48)
                                                          have qq78 := @Cash.Proof.heqMul ℝ _ (Cash.Proof.node qq60 qq66) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq70 qq74 qq77
                                                          have qq79 := @Cash.Proof.cLeaf ℝ qq7 qq49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have qq80 := Cash.Proof.both _ _ _ _ _ _ _ qq79 qq64 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                          have qq82 := fun (qq69 : Cash.Proof.Holds Cash.Proof.Kind.gt qq70) => have qq81 := (Cash.Proof.hadd _ _ _ _ _ qq69 (Cash.Proof.heqMul _ _ _ qq78 qq73) qq80 :);
                                                            (Cash.Proof.hfalse qq81 :)
                                                          have qq85 := fun (qq1 : ¬qq5 = qq4) => have qq83 := (Or.resolve_left (Or.imp qq62 qq68 (Cash.Proof.neCases _ _ _ qq1)) qq82 :); have qq84 := (Cash.Proof.hadd _ _ _ _ _
                                                            (Cash.Proof.heqMul _ _ _ qq42 qq51) qq83 qq80 :); (Cash.Proof.hfalse qq84 :)
                                                          exact Classical.byContradiction qq85)
    rw [← e, ei]
    refine v.trans (P.cold.mono (smul_nonneg hr.le (lot_nn _))
      (net_nn _ _ (fun _ => zero_le_one)) ?_)
    intro z
    simp only [map_smul,bill_lot,Pattern.value_place,D,Pattern.cost_pi,Pattern.cost_line,
      QPrice.pull_dist,← Finset.sum_mul,smul_eq_mul,value_net,Pi.one_apply,one_mul]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 _ _ _
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let qq3 := Nat.cast n * log 2
     let qq4 := ∑ i_1 : V × V, QPrice.dist z (i i_1.1) (i i_1.2)
     let qq6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have qq7 := @Cash.Proof.epsL ℝ qq6 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
     have qq8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast n) _ _ _ 1 qq7) rfl
     have qq9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 (Nat.cast n)) (@Cash.Proof.normAtom ℝ qq6 (log 2)) qq8
     let qq10 := Cash.Proof.pre (Nat.cast n) 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
     have qq11 := @Cash.Proof.cLeaf ℝ qq6 qq10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq6) (Cash.Proof.normNeg _ _ _ qq9 qq11) (@Cash.Proof.azl ℝ _ _)
     have qq14 := fun (qq5 : qq3 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq12 qq5
     let qq16 := Cash.Proof.pre qq3⁻¹ 1 Cash.Proof.eps
     have qq17 := Cash.Proof.preL (log 2) _ _ _ 1 (@Cash.Proof.epsL ℝ qq6 qq16)
     have qq18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast n) _ _ _ 1 qq17) (@Eq.refl Bool true)
     have qq19 := Cash.Proof.normMul _ _ _ _ _ qq9 (@Cash.Proof.invOther ℝ _ qq3 qq3 _ _ qq9 qq9 (@Cash.Proof.normAtom ℝ _ _)) qq18
     let qq20 := Cash.Proof.pre (log 2) 1 qq16
     let qq21 := Cash.Proof.pre (Nat.cast n) 1 qq20
     have qq22 := @Cash.Proof.cLeaf ℝ qq6 qq21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq6) (Cash.Proof.normNeg _ _ _ qq19 qq22) (@Cash.Proof.aj ℝ _ _ _)
     have qq25 := fun (qq15 : qq3 * qq3⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq23 qq15
     have qq26 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq6 qq3))
     have qq28 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     have qq29 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ qq6) (@Cash.Proof.normOne ℝ qq6) qq28
     have qq30 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq31 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ qq29 qq30
     have qq32 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have qq33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 (Nat.cast n)) qq31 qq32
     have qq34 := @Cash.Proof.sendGap ℝ qq6 ℕ (Cash.embeddingNat ℝ) 0 n rfl hn
     have qq35 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
     have qq36 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ qq33 qq34) (Cash.Proof.right0 _ _ _ _ _ qq30 qq35)
     have qq37 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 (log 2)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ qq6) (@Cash.Proof.azl ℝ _ _))
       (@Cash.Proof.azr ℝ _ _)) log2pos
     have qq38 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ qq36 qq37 qq8
     have qq39 := @Cash.Proof.cLeaf ℝ qq6 qq10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq41 := fun (qq27 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ qq10)) => have qq40 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq27 qq38 qq39 :); (Cash.Proof.hfalse qq40 :)
     have qq42 := Or.resolve_left (Or.imp qq14 qq25 (And.right (And.right qq26))) qq41
     let qq43 := Cash.Proof.pre qq4 1 Cash.Proof.eps
     have qq44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 qq43) (@Eq.refl Bool true)
     have qq45 := @Cash.Proof.preR ℝ _ qq4 qq21 Cash.Proof.eps qq21 1 (@Cash.Proof.epsR ℝ qq6 qq21)
     have qq46 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq45 (@Eq.refl Bool true)
     let qq47 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq43
     let qq48 := Cash.Proof.pre qq4 1 qq21
     have qq49 := @Cash.Proof.ajs ℝ qq6 qq47 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq48)
     have qq50 := Cash.Proof.heqMul _ _ _ qq42 (Cash.Proof.mulL _ _ _ _ _ _ qq44 qq46 qq49)
     have qq51 := @Cash.Proof.preL ℝ _ qq4 Cash.Proof.eps qq10 qq10 1 (@Cash.Proof.epsL ℝ qq6 qq10)
     have qq52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq51 (@Eq.refl Bool true)
     have qq53 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq4) qq9 qq52
     have qq54 := @Cash.Proof.preR ℝ _ (log 2) qq16 Cash.Proof.eps qq16 1 (@Cash.Proof.epsR ℝ qq6 qq16)
     have qq55 := @Cash.Proof.preR ℝ _ (Nat.cast n) qq16 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) qq20 1 qq54
     have qq56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR ℝ _ qq4 qq16 qq10 qq21 1 qq55) rfl
     have qq57 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 (qq3⁻¹)) qq53 qq56
     have qq58 := @Cash.Proof.cLeaf ℝ qq6 qq43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let qq59 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq43
     have qq60 := @Cash.Proof.normNeg ℝ _ qq4 qq47 qq59 (@Cash.Proof.normAtom ℝ qq6 qq4) qq58
     have qq61 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq48) qq59
     have qq64 := fun (qq1 : ¬r * ((∑ i_1 : V × V, QPrice.dist z (i i_1.1) (i i_1.2)) * qq3) ≤ qq4) => have qq62 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq57 qq60 qq61)
       (@Cash.Proof.negLE ℝ _ _ qq4 qq1) :); have qq63 := (Cash.Proof.hadd _ _ _ _ _ qq50 qq62 (@Cash.Proof.both ℝ _ _ qq47 _ qq59 _ _ _ (@Cash.Proof.cLeaf ℝ _ qq48 _ _ (@Eq.refl Bool true)) qq58 (@Cash.Proof.azl ℝ _ _)) :);
       (Cash.Proof.hfalse qq63 :)
     exact Classical.byContradiction qq64)

end OAI.NumberTheory.RankCircuits.PF
