-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Padded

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

namespace Plan

variable (p : Plan K)

/-- Recoverable margin at each noise sensor. -/
structure Margin (P : Setup F S) (ι : K →+* F) (extra : ℝ) where
  r : p.I → ℝ
  cost : ∑ i, (p.refCost i - r i) ≤ p.eps + extra
  earn (i) (x : Batch P K) :
    Sealed ι (p.band i) 1 (p.wall i) x → p.u * x.e ≤ p.limit i →
      r i ≤ p.h * x.excess (p.band i) 1 + p.eps * (p.limit i - p.u * x.e)

/-- Extra fee multiplier, per unit g+log L, in coarse perturbation. -/
def premium (K : Type) [Field K] [NumberField K] (C D : ℝ) :=
  D * C * (rdLog K / 2 + 10)

theorem ref_bound (i) :
    p.refCost i ≤ p.C * (rdLog K / 2 + 10) / p.t.L := by
  rw [refCost,h,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases le_total ((p.band i).target K) 0 with n|n
  · exact (mul_nonpos_of_nonneg_of_nonpos (by (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1 qi2
                                               let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                               have q3 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (span p.t))
                                               have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre p.t.a 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre p.t.a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 p.t.a) q5
                                               have q7 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre p.t.a 1 Cash.Proof.eps))
                                               have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q6 q7
                                               have q11 := fun (q1 : ¬0 ≤ p.t.a) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q8 (Cash.Proof.negLE _ _ _ q1) :); have q10 := (Cash.L.intersect _ 1 2 (Cash.L.packD _ _ q3)
                                                 (Cash.L.negD _ _ 1 q4 (Cash.L.packD _ _ q9)) :); (Cash.L.botD _ q10 :)
                                               exact Classical.byContradiction q11)) n).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                   rename_i qi1 qi2
                                                                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                                                   let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                                   have q5 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
                                                                                                     (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@rdLog_nonneg _ _ qi2)
                                                                                                   have q6 := @Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                                                                                                   have q7 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                                                                   have q8 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩)
                                                                                                     (⟨1, 0, 0⟩) rfl
                                                                                                   have q9 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                                                                   have q10 := Cash.L.log2Upper _ _ q7 (Cash.Proof.left1 _ _ _ _ _ q8 q9)
                                                                                                   have q11 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩)
                                                                                                     (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                                                   have q12 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                                                   have q13 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q12 rfl
                                                                                                   have q14 := Cash.Proof.mulL _ _ _ _ _ _ q11 q13 (@Cash.Proof.aj ℝ _ _ _)
                                                                                                   have q15 := Cash.L.posScaleD _ _ _ 1 q6 q14 (Cash.L.packD _ _ q10)
                                                                                                   have q16 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                                                                                                     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q15
                                                                                                   have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1386294380, 0, 0⟩) (⟨1386294380, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                                                   have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1386294380, 0, 0⟩) (⟨0, 2000000000, 0⟩) q12 rfl
                                                                                                   have q19 := Cash.Proof.mulL _ _ _ _ _ _ q17 q18 (@Cash.Proof.aj ℝ _ _ _)
                                                                                                   have q20 := Cash.Proof.hmul _ _ _ _ _ q16 (@Cash.Proof.hpos ℝ q4 (⟨1386294380, 0, 0⟩) rfl) q19
                                                                                                   have q21 := @Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                                                                                                   have q22 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                                                                   have q23 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                                     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                                   have q24 := Cash.L.log2Lower _ _ q7 (Cash.Proof.left0 _ _ _ _ _ q22 q23)
                                                                                                   have q25 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩)
                                                                                                     (⟨0, 1, 0⟩) rfl
                                                                                                   have q26 := Cash.Proof.both _ _ _ _ _ _ _ q22 q25 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                                                   have q27 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                                                   have q28 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q12 rfl
                                                                                                   have q29 := Cash.Proof.mulL _ _ _ _ _ _ q27 q28 (@Cash.Proof.aj ℝ _ _ _)
                                                                                                   have q30 := Cash.L.posScaleD _ _ _ 2 q21 q29 (Cash.L.negD _ _ 1 q26 (Cash.L.packD _ _ q24))
                                                                                                   have q31 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                   have q32 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                                                     (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                                                                                   have q33 := Cash.Proof.both _ _ _ _ _ _ _ q31 q32 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                                                   have q34 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                                                                                                     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q33 q30)
                                                                                                   have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1386294360, 0, 0⟩) (⟨0, 1386294360, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                                                   have q36 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1386294360, 0, 0⟩) (⟨2000000000, 0, 0⟩) q12 rfl
                                                                                                   have q37 := Cash.Proof.mulL _ _ _ _ _ _ q35 q36 (@Cash.Proof.aj ℝ _ _ _)
                                                                                                   have q38 := Cash.Proof.hmul _ _ _ _ _ q34 (@Cash.Proof.hpos ℝ q4 (⟨1386294360, 0, 0⟩) rfl) q37
                                                                                                   have q39 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨1386294380, 0, 0⟩) (⟨0, 1386294360, 0⟩) (⟨20, 0, 0⟩) rfl
                                                                                                   have q40 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                                                     (⟨0, 2000000000, 0⟩) (⟨2000000000, 0, 0⟩) rfl
                                                                                                   have q41 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨20, 0, 0⟩ Cash.Proof.eps)
                                                                                                   have q42 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q20 q38 (Cash.Proof.both _ _ _ _ _ _ _ q39 q40 q41)
                                                                                                   let q44 := Cash.Proof.pre (rdLog K) 1 Cash.Proof.eps
                                                                                                   let q45 := Cash.Proof.pre p.C 1 Cash.Proof.eps
                                                                                                   have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q45) rfl
                                                                                                   have q47 := Cash.Proof.preL p.C _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q44)
                                                                                                   have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) q47 rfl
                                                                                                   let q49 := Cash.Proof.leaf ⟨1, 0, 0⟩ q45
                                                                                                   have q50 := @Cash.Proof.ajs ℝ q4 q49 (Cash.Proof.leaf ⟨1, 0, 19⟩ (Cash.Proof.pre p.C 1 q44))
                                                                                                   have q52 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                   have q53 := Cash.Proof.left0 _ _ _ _ _ q52 (@Cash.Proof.azl ℝ q4 q49)
                                                                                                   have q54 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
                                                                                                   have q55 := @Cash.Proof.cLeaf ℝ q4 q45 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                   have q56 := Cash.Proof.both _ _ _ _ _ _ _ q31 q55 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                                                   have q57 := @Cash.Proof.cLeaf ℝ q4 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                   have q58 := Cash.Proof.both _ _ _ _ _ _ _ q52 q57 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                                                   have q59 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q49 _ _ (@Cash.Proof.normAtom ℝ _ _)
                                                                                                     (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q31) (@Cash.Proof.ajs ℝ _ q49 _)) (@abs _ _ qi2 p)
                                                                                                   have q60 := Cash.L.negD _ _ 6 q56 (Cash.L.negD _ _ 5 q58 (Cash.L.packD _ _ q59))
                                                                                                   have q62 := fun (q51 : Cash.L.D q49 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q49)
                                                                                                     (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q53 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q51 q54 q60 (@Cash.L.topD ℝ _ _) rfl
                                                                                                   have q63 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                                                   have q64 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 2) q63
                                                                                                   have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q44) rfl
                                                                                                   have q66 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rdLog K)) q64 q65
                                                                                                   have q67 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (rdLog K) 2) q66
                                                                                                   have q68 := Cash.Proof.normAdd _ _ _ _ _ q67 (@Cash.Proof.normNat ℝ q4 10) (@Cash.Proof.ajs ℝ _ _ _)
                                                                                                   have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q45) rfl
                                                                                                   have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q47 rfl
                                                                                                   have q71 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨10, 0, 0⟩ q45) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre p.C 1 q44))
                                                                                                   have q72 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 p.C) q68 (Cash.Proof.mulR _ _ _ _ _ _ q69 q70 q71)
                                                                                                   have q73 := @Cash.Proof.cLeaf ℝ q4 q45 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                                                                                   have q74 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre p.C 1 q44) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                                                                   have q75 := Cash.Proof.both _ _ _ _ _ _ _ q74 q73 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                                                   have q76 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (Cash.Proof.normNeg _ _ _ q72 q75) (@Cash.Proof.azl ℝ _ _)
                                                                                                   have q78 := @Cash.Proof.cLeaf ℝ q4 q45 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                                                                                                   have q79 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre p.C 1 q44) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                                                                   have q80 := Cash.Proof.both _ _ _ _ _ _ _ q79 q78 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                                                   have q81 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨2, 0, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q45) rfl
                                                                                                   have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 (Cash.Proof.pre p.C 1 q44))
                                                                                                     (@Eq.refl Bool true)
                                                                                                   have q83 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.C 1 q44)) (Cash.Proof.leaf ⟨20, 0, 0⟩ q45)
                                                                                                   have q85 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q45) rfl
                                                                                                   have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) (@Cash.Proof.epsR ℝ q4 (Cash.Proof.pre p.C 1 q44)) rfl
                                                                                                   have q87 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 19⟩ (Cash.Proof.pre p.C 1 q44)) q49
                                                                                                   have q91 := @Cash.Proof.cLeaf ℝ q4 q44 (⟨1, 0, 19⟩) (⟨0, 1, 19⟩) rfl
                                                                                                   have q92 := Cash.Proof.both _ _ _ _ _ _ _ q31 q91 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                                                   have q94 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                                                   have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 19⟩) (⟨20, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q44) rfl
                                                                                                   have q96 := Cash.Proof.mulL _ _ _ _ _ _ q94 q95 (@Cash.Proof.aj ℝ _ _ _)
                                                                                                   have q99 := @Cash.Proof.cLeaf ℝ q4 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                   have q101 := fun (q1 : ¬0 ≤ p.C * (rdLog K / 2 + 10)) => have q77 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q76
                                                                                                     (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q84 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl)
                                                                                                     (Cash.Proof.mulL _ _ _ _ _ _ q82 q81 q83) (Cash.L.negD _ _ 1 q80 (Cash.L.packD _ _ q77)) :); have q88 := (Cash.L.posScaleD _ _ _ _
                                                                                                     (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 19⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q86 q85 q87) q84 :); have q90 := (fun (q43 : Cash.L.D
                                                                                                     (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 19⟩ q44)) 5) => Cash.L.Product.conflict _ _ _
                                                                                                     (Cash.Proof.mulR _ _ _ _ _ _ q46 q48 q50) _ _ _ (Cash.L.refute _ _ q62) q43 q88 rfl :); have q93 := (@Cash.L.unpackD ℝ q4 (Cash.Proof.node
                                                                                                     (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 19⟩ q44)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q92
                                                                                                     (Cash.L.refute _ _ q90)) :); have q97 := (Cash.Proof.hmul _ _ _ _ _ q93 (@Cash.Proof.hpos ℝ q4 (⟨20, 0, 0⟩) rfl) q96 :);
                                                                                                     have q98 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q42 q97 (@Cash.Proof.right0 ℝ _ _ _ _ _ _
                                                                                                     (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :); have q100 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                                                                                                     (Cash.L.unpackD _ _ (Cash.L.packD _ _ q5)) q98 q99 :); (Cash.Proof.hfalse q100 :)
                                                                                                   exact Classical.byContradiction q101))
  · have b : p.t.a ≤ p.C * (p.band i).a := by (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1 qi2
                                               let q2 := (p.band i).a
                                               let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                               have q4 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log p.C) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (log p.C)) q4
                                               have q6 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log p.C⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (log p.C⁻¹)) q6
                                               have q8 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log p.C) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log p.C⁻¹) 1 Cash.Proof.eps))
                                               have q9 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q5 q7 q8) (And.right (And.right (Cash.L.Rules.inv p.C)))
                                               have q10 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log p.C) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q11 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log p.C⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q12 := Cash.Proof.both _ _ _ _ _ _ _ q10 q11 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                               have q13 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log p.C) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                                 (log p.C⁻¹) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q12 (Cash.L.packD _ _ q9))
                                               let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.t.a 1 (Cash.Proof.pre p.C⁻¹ 1 Cash.Proof.eps))
                                               let q16 := Cash.Proof.pre (Cash.L.Lg q15) 1 Cash.Proof.eps
                                               let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
                                               let q18 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.t.a 1 Cash.Proof.eps))) 1 Cash.Proof.eps
                                               let q19 := Cash.Proof.node (Cash.Proof.node q17 (Cash.Proof.leaf ⟨0, 1, 0⟩ q18)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log p.C⁻¹) 1 Cash.Proof.eps))
                                               have q20 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.t.a 1 Cash.Proof.eps))
                                               have q21 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.normAtom ℝ q3
                                                 (log p.C⁻¹))
                                               have q22 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre p.C⁻¹ 1 Cash.Proof.eps)
                                               have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL p.t.a _ _ _ 1 q22) rfl
                                               have q24 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log p.C⁻¹) 1 Cash.Proof.eps))
                                               have q25 := @Cash.Proof.cLeaf ℝ q3 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q26 := Cash.Proof.left1 _ _ _ _ _ q25 (@Cash.Proof.azr ℝ q3 q17)
                                               have q27 := Cash.Proof.both _ _ _ _ _ _ _ q26 q11 (@Cash.Proof.azr ℝ q3 q17)
                                               have q28 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q20 q21 (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q15) q23 q24 q27
                                               have q30 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (span p.t))
                                               have q32 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 p.C))
                                               let q38 := Cash.Proof.pre p.C 1 Cash.Proof.eps
                                               have q39 := @Cash.Proof.cLeaf ℝ q3 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q40 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 p.C) q39
                                               have q41 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q38)
                                               have q42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q40 q41
                                               have q45 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q46 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q38)
                                               have q47 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                                               have q48 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q49 := @Cash.Proof.cLeaf ℝ q3 q38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q50 := Cash.Proof.both _ _ _ _ _ _ _ q48 q49 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                               have q51 := Cash.Proof.both _ _ _ _ _ _ _ q45 q39 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                               have q52 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 p.C) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q48)
                                                 (@Cash.Proof.ajs ℝ _ _ _)) (@abs _ _ qi2 p)
                                               have q53 := Cash.L.negD _ _ 6 q50 (Cash.L.negD _ _ 5 q51 (Cash.L.packD _ _ q52))
                                               have q55 := fun (q44 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q38) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 p.C)
                                                 (@Cash.Proof.normAtom ℝ q3 (log p.C))) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) (Cash.Proof.left0 _ _ _ _ _ q45 q46) (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q44 q47 q53 (@Cash.L.topD ℝ _ _) rfl
                                               have q57 := fun (q37 : p.C ≤ 0) => have q43 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q42 q37 :); have q56 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q43) (Cash.L.negD _ _ _ q39
                                                 (Cash.L.refute _ _ q55)) :); (Cash.L.botD _ q56 :)
                                               have q58 := fun (q31 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.C⁻¹ 1 Cash.Proof.eps)) 6) => have q36 := (fun (q33 : 0 < p.C⁻¹) =>
                                                 have q34 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q33 :); have q35 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q34) q31 :); (Cash.L.botD _ q35 :) :);
                                                 (Or.elim (And.left q32) q36 q57 :)
                                               have q60 := fun (q29 : Cash.L.D q15 6) => Cash.L.Product.conflict _ _ _ q23 1 _ _ (Cash.L.packD _ _ q30) (Cash.L.refute _ _ q58) q29 rfl
                                               have q61 := @Cash.L.weaken ℝ _ q15 1 3 rfl (Cash.L.refute _ _ q60)
                                               have q62 := fun (q14 : Cash.L.D q19 3) => Cash.L.orClash _ _ _ _ q28 q61 q14
                                               have q63 := @Cash.L.unpackD ℝ q3 q19 Cash.Proof.Kind.eq (Cash.L.refute _ _ q62)
                                               let q65 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.C 1 (Cash.Proof.pre q2 1 Cash.Proof.eps))
                                               let q66 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q65) 1 Cash.Proof.eps)
                                               let q67 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) q66
                                               have q69 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q3)
                                                 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (Band.pos (p.band i))
                                               have q71 := fun (q68 : Cash.L.D q65 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ q38 _ _ _ _ _ (@Cash.Proof.preL ℝ _ _ _ _ _ 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ 1 _
                                                 (Cash.L.refute _ _ q55) (Cash.L.packD _ _ q69) q68 rfl
                                               have q72 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre q2 1 Cash.Proof.eps)
                                               have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL p.C _ _ _ 1 q72) (@Eq.refl Bool true)
                                               have q74 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 p.C) (@Cash.Proof.normAtom ℝ q3 q2) q73
                                               have q75 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre p.C 1 (Cash.Proof.pre q2 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q76 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 p.t.a) (Cash.Proof.normNeg _ _ _ q74 q75) (@Cash.Proof.aj ℝ _ _ _)
                                               let q82 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))) 1 Cash.Proof.eps
                                               have q83 := Eq.trans (@Cash.Rules.div_rule ℝ q3 p.t.a p.C) (@Cash.Proof.normMul ℝ _ _ _ _ _ q15 (@Cash.Proof.normAtom ℝ q3 p.t.a) (@Cash.Proof.normAtom ℝ _ _) q23)
                                               have q84 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre p.t.a 1 (Cash.Proof.pre p.C⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q85 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) (Cash.Proof.normNeg _ _ _ q83 q84) (@Cash.Proof.aj ℝ _ _ _)
                                               have q86 := @Encoder.Design.Good.lower _ _ qi2 _ _ _ _ _ _ _ _ _ _ (@good _ _ qi2 p) i
                                               have q87 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q85 q86
                                               have q88 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q89 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre p.t.a 1 (Cash.Proof.pre p.C⁻¹ 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q90 := Cash.Proof.both _ _ _ _ _ _ _ q88 q89 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                               have q91 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
                                               have q92 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q93 := Cash.Proof.left0 _ _ _ _ _ q92 (@Cash.Proof.azl ℝ q3 q15)
                                               have q94 := @Cash.Proof.cLeaf ℝ q3 q82 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q95 := Cash.Proof.left1 _ _ _ _ _ q94 (@Cash.Proof.azr ℝ q3 q17)
                                               have q96 := @Cash.L.topD ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
                                               have q98 := fun (q81 : Cash.L.D (Cash.Proof.node q17 (Cash.Proof.leaf ⟨0, 1, 0⟩ q82)) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                 (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q15) q91 q93 q95 _ _ 6 _ (Cash.L.refute _ _ q60) q96 (Cash.L.negD _ _ 5 q90 (Cash.L.packD _ _ q87)) q81 (@Eq.refl Bool true)
                                               have q99 := @Cash.Proof.cLeaf ℝ q3 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q100 := Cash.Proof.both _ _ _ _ _ _ _ q99 q94 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                               let q101 := Cash.Proof.leaf ⟨1, 0, 0⟩ q82
                                               have q102 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q16) q101) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q100 (Cash.L.refute _ _ q98))
                                               have q104 := Cash.Proof.both _ _ _ _ _ _ _ q99 (@Cash.Proof.right0 ℝ _ _ q101 _ _ q101 q25 (@Cash.Proof.azl ℝ _ q101)) (@Cash.Proof.azl ℝ q3 q101)
                                               have q105 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log p.C⁻¹) 1 Cash.Proof.eps)) q66
                                               have q106 := @Cash.Proof.aj ℝ q3 q101 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log p.C⁻¹) 1 Cash.Proof.eps)) q66)
                                               let q109 := Cash.Proof.node q101 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log p.C) 1 Cash.Proof.eps)) q66)
                                               have q110 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 p.C) (@Cash.Proof.normAtom ℝ q3 (log p.C))) q91
                                                 (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q65) q73 (@Cash.Proof.ajs ℝ _ _ q101) (@Cash.Proof.both ℝ _ _ _ q101 _ _ _ _ q94 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q10 (@Cash.Proof.azl ℝ _ _))
                                                 (@Cash.Proof.azl ℝ _ _))
                                               have q111 := @Cash.L.weaken ℝ _ q65 1 3 rfl (Cash.L.refute _ _ q71)
                                               have q112 := @Cash.Proof.cLeaf ℝ q3 q82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q113 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg q65) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q114 := Cash.Proof.both _ _ _ _ _ _ _ q4 q113 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                               have q115 := Cash.Proof.both _ _ _ _ _ _ _ q112 q114 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                               have q117 := fun (q108 : Cash.L.D q109 3) => Cash.L.orClash _ _ _ _ q110 q111 (Cash.L.negD _ _ _ q115 q108)
                                               have q118 := @Cash.L.unpackD ℝ q3 q109 Cash.Proof.Kind.eq (Cash.L.refute _ _ q117)
                                               have q119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q82) rfl
                                               have q120 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (log p.C) 1 Cash.Proof.eps)
                                               have q121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q120 rfl
                                               have q122 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Cash.L.Lg q65) 1 Cash.Proof.eps)
                                               have q123 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q122 (@Eq.refl Bool true)
                                               have q124 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log p.C) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q65) 1 Cash.Proof.eps))
                                               have q125 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q82) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log p.C) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                 (Cash.Proof.pre (Cash.L.Lg q65) 1 Cash.Proof.eps)))
                                               have q126 := Cash.Proof.mulL _ _ _ _ _ _ q119 (Cash.Proof.mulL _ _ _ _ _ _ q121 q123 q124) q125
                                               have q127 := Cash.Proof.both _ _ _ _ _ _ _ q112 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ q66 _ _ _ q113 (@Cash.Proof.azr ℝ _ _)) q8) (@Cash.Proof.azl ℝ _ _)
                                               have q130 := fun (q1 : ¬p.t.a ≤ p.C * q2) => have q77 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q76 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q79 := (fun (q64 : Cash.L.D q67 6) =>
                                                 Cash.L.OrderBox.conflict _ _ _ _ _ _ q20 (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q65) (@Cash.Proof.left1 ℝ _ _ _ q65 _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _))
                                                 (@Cash.Proof.left1 ℝ _ _ q66 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) _ _ 1 _ (@Cash.L.topD ℝ _ _) (Cash.L.refute _ _ q71) (Cash.L.packD _ _ q77) q64 rfl :);
                                                 have q80 := (@Cash.L.unpackD ℝ q3 q67 Cash.Proof.Kind.gt (Cash.L.refute _ _ q79) :); have q103 := (Cash.Proof.hadd _ _ _ _ _ q80 q102 (@Cash.Proof.left0 ℝ _ _ q66 _ _ _
                                                 (@Cash.Proof.right1 ℝ _ _ q101 _ _ _ (@Cash.Proof.aj ℝ _ _ q101) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q66)) :); have q107 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q63 q103
                                                 (Cash.Proof.both _ _ _ _ _ _ _ q104 q105 q106) :); have q128 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q107 (Cash.Proof.heqMul _ _ _ q118 q126) q127 :);
                                                 have q129 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q13 q128 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q4 q6 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q129 :)
                                               exact Classical.byContradiction q130)
    apply (mul_le_mul_of_nonneg_right b n).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (coarse_target _ (p.good.ratio i)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                            rename_i qi1 qi2
                                                                            let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                            let q3 := Cash.Proof.pre p.C 1 Cash.Proof.eps
                                                                            have q4 := @Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                                                                            have q5 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have q6 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                                                                            have q7 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have q8 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 p.C) q8
                                                                            have q10 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                                                                            have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q9 q10
                                                                            have q13 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl)
                                                                            have q14 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have q15 := Cash.Proof.both _ _ _ _ _ _ _ q14 q7 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                            have q16 := Cash.Proof.both _ _ _ _ _ _ _ q5 q8 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                            have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 p.C) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                              (@Cash.Proof.normOne ℝ _) q14) (@Cash.Proof.ajs ℝ _ _ _)) (@abs _ _ qi2 p)
                                                                            have q18 := Cash.L.negD _ _ 6 q15 (Cash.L.negD _ _ 5 q16 (Cash.L.packD _ _ q17))
                                                                            have q20 := fun (q1 : ¬0 ≤ p.C) => have q12 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 (Cash.Proof.negLE _ _ _ q1) :);
                                                                              (Cash.L.OrderBox.conflict _ _ _ _ _ _ q4 (@Cash.L.linkOne ℝ q2 Cash.L.Rules.realLaw) (Cash.Proof.left0 _ _ _ _ _ q5 q6) (@Cash.Proof.azr ℝ _ _) 2 1 5 _
                                                                                 (Cash.L.negD _ _ 1 q7 (Cash.L.packD _ _ q12)) q13 q18 (@Cash.L.topD ℝ _ _) rfl :)
                                                                            exact Classical.byContradiction q20))

variable {p} {ι : K →+* F} {extra : ℝ} [IsGalois ℚ K]

/-- Coarse: margin zero via harvest. -/
theorem coarse [Laws P] [Harvest P] (hard : p.soft = false)
    (fee : premium K p.C p.D * (p.g + log p.t.L) ≤ extra) :
    Nonempty (p.Margin P ι extra) := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · apply le_trans _ (fee.trans (le_add_of_nonneg_left p.eps_pos.1.le))
    simp_rw [sub_zero]
    apply (Finset.sum_le_sum fun i _ => p.ref_bound i).trans
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,premium]
    apply (mul_le_mul_of_nonneg_right (p.good.hard hard) (by (set_option backward.isDefEq.respectTransparency false in
                                                              rename_i qi1 qi2 _ _ _
                                                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                              have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                              let q4 : ℝ := Nat.cast p.t.L
                                                              let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                              have q6 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@rdLog_nonneg _ _ qi2)
                                                              have q7 := @Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
                                                              have q8 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                              have q9 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q10 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                              have q11 := Cash.L.log2Upper _ _ q8 (Cash.Proof.left1 _ _ _ _ _ q9 q10)
                                                              have q12 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                              have q13 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                              have q14 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q13 rfl
                                                              have q15 := Cash.Proof.mulL _ _ _ _ _ _ q12 q14 (@Cash.Proof.aj ℝ _ _ _)
                                                              have q16 := Cash.L.posScaleD _ _ _ 1 q7 q15 (Cash.L.packD _ _ q11)
                                                              have q17 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q16
                                                              have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1386294380, 0, 0⟩) (⟨1386294380, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                              have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1386294380, 0, 0⟩) (⟨0, 2000000000, 0⟩) q13 rfl
                                                              have q20 := Cash.Proof.mulL _ _ _ _ _ _ q18 q19 (@Cash.Proof.aj ℝ _ _ _)
                                                              have q21 := Cash.Proof.hmul _ _ _ _ _ q17 (@Cash.Proof.hpos ℝ q5 (⟨1386294380, 0, 0⟩) rfl) q20
                                                              let q23 := Cash.Proof.pre (rdLog K) 1 Cash.Proof.eps
                                                              let q24 := Cash.Proof.pre p.C 1 Cash.Proof.eps
                                                              have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q24) rfl
                                                              have q26 := Cash.Proof.preL p.C _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q23)
                                                              have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) q26 rfl
                                                              let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
                                                              have q29 := @Cash.Proof.ajs ℝ q5 q28 (Cash.Proof.leaf ⟨1, 0, 19⟩ (Cash.Proof.pre p.C 1 q23))
                                                              have q31 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q32 := Cash.Proof.left0 _ _ _ _ _ q31 (@Cash.Proof.azl ℝ q5 q28)
                                                              have q33 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
                                                              have q34 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q35 := @Cash.Proof.cLeaf ℝ q5 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q36 := Cash.Proof.both _ _ _ _ _ _ _ q34 q35 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                              have q37 := @Cash.Proof.cLeaf ℝ q5 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q38 := Cash.Proof.both _ _ _ _ _ _ _ q31 q37 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                              have q39 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q28 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                (@Cash.Proof.normOne ℝ _) q34) (@Cash.Proof.ajs ℝ _ q28 _)) (@abs _ _ qi2 p)
                                                              have q40 := Cash.L.negD _ _ 6 q36 (Cash.L.negD _ _ 5 q38 (Cash.L.packD _ _ q39))
                                                              have q42 := fun (q30 : Cash.L.D q28 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q28) (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q32
                                                                (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q30 q33 q40 (@Cash.L.topD ℝ _ _) rfl
                                                              have q44 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps)
                                                              have q45 := Cash.Proof.preL p.C _ _ _ 1 (Cash.Proof.preL (rdLog K) _ _ _ 1 q44)
                                                              have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 (@Eq.refl Bool true)
                                                              have q47 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (Cash.Proof.preL p.C _ _ _ 1 q44) rfl
                                                              have q48 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.C 1 (Cash.Proof.pre (rdLog K) 1 (Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨20, 0, 0⟩
                                                                (Cash.Proof.pre p.C 1 (Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps)))
                                                              have q55 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q56 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) q55
                                                              have q57 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps))
                                                              have q58 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q56 q57
                                                              have q60 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q5 p.t.L)
                                                              have q62 := fun (q54 : q4 < 0) => have q59 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q58 q54 :); have q61 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q59)
                                                                (Cash.L.negD _ _ 5 q55 (Cash.L.packD _ _ q60)) :); (Cash.L.botD _ q61 :)
                                                              have q64 := fun (q49 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps)) 2) => have q53 := (fun (q50 : 0 ≤ q4⁻¹) =>
                                                                have q51 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q50 :); have q52 := (Cash.L.intersect _ 5 _ (Cash.L.packD _ _ q51) q49 :);
                                                                (Cash.L.botD _ q52 :) :); (Or.elim (And.left (@Cash.Rules.inv_rule ℝ q5 q4)) q53 q62 :)
                                                              have q65 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                              have q66 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 2) q65
                                                              have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q23) rfl
                                                              have q68 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (rdLog K)) q66 q67
                                                              have q69 := Eq.trans (@Cash.Rules.div_rule ℝ q5 (rdLog K) 2) q68
                                                              have q70 := Cash.Proof.normAdd _ _ _ _ _ q69 (@Cash.Proof.normNat ℝ q5 10) (@Cash.Proof.ajs ℝ _ _ _)
                                                              have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q24) rfl
                                                              have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q26 rfl
                                                              have q73 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨10, 0, 0⟩ q24) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre p.C 1 q23))
                                                              have q74 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 p.C) q70 (Cash.Proof.mulR _ _ _ _ _ _ q71 q72 q73)
                                                              have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q45 rfl
                                                              have q76 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (Cash.Proof.preL p.C _ _ _ 1 q44) rfl
                                                              have q77 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre p.C 1 (Cash.Proof.pre (rdLog K) 1 (Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨10, 0, 0⟩
                                                                (Cash.Proof.pre p.C 1 (Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps)))
                                                              have q78 := Cash.Proof.normMul _ _ _ _ _ q74 (@Cash.Proof.normAtom ℝ q5 (q4⁻¹)) (Cash.Proof.mulL _ _ _ _ _ _ q75 q76 q77)
                                                              have q79 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre p.C 1 (Cash.Proof.pre (rdLog K) 1 (Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps))) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                              have q80 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre p.C 1 (Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps)) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                                              have q81 := Cash.Proof.both _ _ _ _ _ _ _ q79 q80 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                              have q82 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ q4) q78) q81
                                                              have q83 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q82 (@Cash.Proof.azl ℝ _ _)
                                                              have q85 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre p.C 1 (Cash.Proof.pre (rdLog K) 1 (Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps))) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                              have q86 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre p.C 1 (Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps)) (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                                                              have q87 := Cash.Proof.both _ _ _ _ _ _ _ q85 q86 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                              have q88 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre p.C 1 (Cash.Proof.pre (rdLog K) 1 (Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps)))
                                                              have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q88 (@Eq.refl Bool true)
                                                              have q90 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre p.C 1 (Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps))
                                                              have q91 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨2, 0, 0⟩) (⟨20, 0, 0⟩) q90 (@Eq.refl Bool true)
                                                              have q95 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q24) rfl
                                                              have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) (@Cash.Proof.epsR ℝ q5 (Cash.Proof.pre p.C 1 q23)) (@Eq.refl Bool true)
                                                              have q97 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 19⟩ (Cash.Proof.pre p.C 1 q23)) q28
                                                              have q101 := @Cash.Proof.cLeaf ℝ q5 q23 (⟨1, 0, 19⟩) (⟨0, 1, 19⟩) rfl
                                                              have q102 := Cash.Proof.both _ _ _ _ _ _ _ q34 q101 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                              have q104 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                              have q105 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 19⟩) (⟨20, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q23) rfl
                                                              have q106 := Cash.Proof.mulL _ _ _ _ _ _ q104 q105 (@Cash.Proof.aj ℝ _ _ _)
                                                              have q108 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨1386294380, 0, 0⟩) (⟨0, 20, 0⟩) (⟨1386294360, 0, 0⟩) rfl
                                                              have q109 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1386294360, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q23)
                                                              have q110 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1386294360, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q23)) (Cash.Proof.leaf ⟨0, 2000000000, 0⟩
                                                                (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                              have q111 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q108 q109) q110
                                                              have q113 := @Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
                                                              have q114 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                              have q115 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                              have q116 := Cash.L.log2Lower _ _ q8 (Cash.Proof.left0 _ _ _ _ _ q114 q115)
                                                              have q117 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q118 := Cash.Proof.both _ _ _ _ _ _ _ q114 q117 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                              have q119 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                              have q120 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q13 rfl
                                                              have q121 := Cash.Proof.mulL _ _ _ _ _ _ q119 q120 (@Cash.Proof.aj ℝ _ _ _)
                                                              have q122 := Cash.L.posScaleD _ _ _ 2 q113 q121 (Cash.L.negD _ _ 1 q118 (Cash.L.packD _ _ q116))
                                                              have q123 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
                                                                (⟨50000000, 0, 34657358⟩) rfl
                                                              have q124 := Cash.Proof.both _ _ _ _ _ _ _ q34 q123 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                              have q125 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q124 q122)
                                                              have q126 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1386294360, 0, 0⟩) (⟨0, 1386294360, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                              have q127 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1386294360, 0, 0⟩) (⟨2000000000, 0, 0⟩) q13 rfl
                                                              have q128 := Cash.Proof.mulL _ _ _ _ _ _ q126 q127 (@Cash.Proof.aj ℝ _ _ _)
                                                              have q129 := Cash.Proof.hmul _ _ _ _ _ q125 (@Cash.Proof.hpos ℝ q5 (⟨1386294360, 0, 0⟩) rfl) q128
                                                              have q131 := @Cash.Proof.cLeaf ℝ q5 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q133 := fun (q1 : ¬0 ≤ p.C * (rdLog K / 2 + 10) / q4) => have q84 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q83 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                                have q92 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q89 q91 q48) (Cash.L.negD _ _ 1 q87 (Cash.L.packD _ _ q84)) :);
                                                                have q94 := (fun (q43 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.C 1 q23)) (Cash.Proof.leaf ⟨20, 0, 0⟩ q24)) 5) => Cash.L.Product.conflict _ _ _
                                                                (Cash.Proof.mulL _ _ _ _ _ _ q46 q47 q48) _ _ _ q43 (Cash.L.refute _ _ q64) q92 rfl :); have q98 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 19⟩) rfl)
                                                                (Cash.Proof.mulL _ _ _ _ _ _ q96 q95 q97) (Cash.L.refute _ _ q94) :); have q100 := (fun (q22 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                                (Cash.Proof.leaf ⟨1, 0, 19⟩ q23)) 5) => Cash.L.Product.conflict _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q25 q27 q29) _ _ _ (Cash.L.refute _ _ q42) q22 q98 rfl :);
                                                                have q103 := (@Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 19⟩ q23)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q102
                                                                (Cash.L.refute _ _ q100)) :); have q107 := (Cash.Proof.hmul _ _ _ _ _ q103 (@Cash.Proof.hpos ℝ q5 (⟨20, 0, 0⟩) rfl) q106 :);
                                                                have q112 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q21 q107 q111 :); have q130 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q112 q129
                                                                (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.cLeaf ℝ _ _ _ _
                                                                (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) :); have q132 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q6)) q130 q131 :);
                                                                (Cash.Proof.hfalse q132 :)
                                                              exact Classical.byContradiction q133))).trans
    have L : 0 < (p.t.L:ℝ) := by (set_option backward.isDefEq.respectTransparency false in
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
                                    Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
                                    (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q2 q4 q14 (@Cash.L.topD ℝ _ _) rfl
                                  have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                    (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q3 p.t.L)
                                  have q18 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q19 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast p.t.L)) q19
                                  have q21 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps))
                                  have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q20 q21
                                  have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast p.t.L)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q3
                                    (Nat.cast p.t.m)) q10) (@Cash.Proof.ajs ℝ _ _ _)) (Lm p.t)
                                  have q26 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q12 q19 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (Cash.L.packD _ _ q25)
                                  have q27 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))
                                  have q28 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps))
                                  have q29 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))
                                  have q30 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q31 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                  have q32 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q33 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q34 := Cash.Proof.both _ _ _ _ _ _ _ q32 q33 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                  have q35 := @Cash.L.topD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                    (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps)))
                                  have q37 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast p.t.L))) => have q23 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 (Cash.Proof.negLT _ _ _ q1) :); have q24 := (Cash.L.intersect _ 5 6
                                    (Cash.L.packD _ _ q17) (Cash.L.negD _ _ 5 q18 (Cash.L.packD _ _ q23)) :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ q27 q28 (Cash.Proof.left1 _ _ _ _ _ q18 q29) (Cash.Proof.left0 _ _ _ _ _ q30 q31) _ _ 6 7
                                                                                                                 (Cash.L.refute _ _ q16) q24 q26 (Cash.L.negD _ _ _ q34 q35) (@Eq.refl Bool true) :)
                                  exact Classical.byContradiction q37)
    apply le_of_eq
    field_simp
  · intro i x s e
    exact add_nonneg (mul_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1 qi2 _ _ _
                                      let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                      have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                      let q4 := Cash.Proof.pre (h p) 1 Cash.Proof.eps
                                      have q5 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                      have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (h p)) q3 q5
                                      have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 (@h_pos _ _ qi2 p)
                                      have q8 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q9 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (h p)) q9
                                      have q11 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                      have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q10 q11
                                      have q15 := fun (q1 : ¬0 ≤ h p) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :); have q14 := (Cash.L.intersect _ 1 2 (Cash.L.packD _ _ q7)
                                        (Cash.L.negD _ _ 1 q8 (Cash.L.packD _ _ q13)) :); (Cash.L.botD _ q14 :)
                                      exact Classical.byContradiction q15)) s.harvest)
      (mul_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1 qi2 _ _ _
                       let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                       have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                       let q4 := Cash.Proof.pre (eps p) 1 Cash.Proof.eps
                       have q5 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                       have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (eps p)) q3 q5
                       have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 (And.left (@eps_pos _ _ qi2 p))
                       have q8 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q9 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (eps p)) q9
                       have q11 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                       have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q10 q11
                       have q15 := fun (q1 : ¬0 ≤ eps p) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :); have q14 := (Cash.L.intersect _ 1 2 (Cash.L.packD _ _ q7) (Cash.L.negD _ _ 1 q8
                         (Cash.L.packD _ _ q13)) :); (Cash.L.botD _ q14 :)
                       exact Classical.byContradiction q15)) (sub_nonneg.mpr e))

def spread (p : Plan K) := p.θ + p.eps

theorem Margin.withdraw [Spectrum.WAPI] [Fintype N] [Nonempty N]
    (m : p.Margin P ι extra) (i)
    {x : Desk P α} {X : α → N → 𝓞 K}
    (tag : Mark ι (p.band i) 1 x X) (noise : p.Noise i X)
    (e : p.t.eu K N * x.H X ≤ p.limit i)
    (s : Reveal x X) :
    0 ≤ p.t.hu N * s.r - p.price i * (p.t.eu K N * x.H X) - m.r i +
      p.spread * (p.limit i - p.t.eu K N * x.H X) := by
  apply le_of_forall_pos_le_add
  intro δ pos
  obtain ⟨y,f,b,h⟩ := tag.batch noise.2 s (div_pos pos (p.t.hu_pos N))
  have earn := m.earn i y f
  rw [p.price_batch,←p.emul (N := N),b] at earn
  have z := mul_le_mul_of_nonneg_left h (p.t.hu_pos N).le
  rw [p.hmul,mul_add,mul_div_cancel₀ _ (p.t.hu_pos N).ne'] at z
  rw [spread]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 _ _ qi5 _
   have q7 := fun (q1 : ¬0 ≤ Wing.hu p.t N * s.r - price p i * (Wing.eu p.t K N * Desk.H x X) - m.r i + (θ p + eps p) * (limit p i - Wing.eu p.t K N * Desk.H x X) + δ) => have q2 : (0 : ℝ) < (θ p) := ((@θ_pos _ _ qi4 p) :);
     have q3 : ((Wing.hu p.t N * s.r - price p i * (Wing.eu p.t K N * Desk.H x X) - m.r i + (θ p + eps p) * (limit p i - Wing.eu p.t K N * Desk.H x X) + δ) : ℝ) < 0 := ((not_le.mp q1) :);
     have q4 : ((Plan.h p * Batch.h y) : ℝ) ≤ (Wing.hu p.t N * s.r + δ) := (z :);
     have q5 : ((m.r i) : ℝ) ≤ (Plan.h p * Batch.h y - price p i * (Wing.eu p.t K N * Desk.H x X) + eps p * (limit p i - Wing.eu p.t K N * Desk.H x X)) := ((earn e) :);
     (lt_irrefl _ (by linear_combination (mul_nonneg (le_of_lt (sub_pos.mpr q2)) (sub_nonneg.mpr e)) + q3 + q4 + q5 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q7)

end Plan

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
