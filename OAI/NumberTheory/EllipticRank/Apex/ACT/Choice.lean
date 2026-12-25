-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Apex.ACT.Grid

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace ACT
variable {G : Grouping A} {s : Spec ι} {B : Block G}

namespace Grid

/-- Knot counts with right-label/left-label ratio at most about `1+t`. -/
lemma sizes {q P t : ℝ} (hq : 0 < q) (hq' : q ≤ 1/10^6)
    (hP : 1/q ≤ P) (ht : 0 < t) (ht' : t ≤ P) :
    ∃ U V H : ℕ, P ≤ V ∧ (1+t)*V ≤ U ∧ (0:ℝ) < H ∧
      H * (V : ℝ) ≤ P^8 ∧
      (1 - 3*q) * ((H+(U:ℝ))*U) ≤ (1+t) * (H*(V:ℝ)) := by
  let V := ⌈P⌉₊
  let U := ⌈(1+t)*V⌉₊
  have hv : P ≤ V ∧ (V:ℝ) ≤ P+1 := ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by (set_option backward.isDefEq.respectTransparency false in
                                                                            have qq4 := fun (qq1 : ¬0 ≤ P) => have qq2 : (P : ℝ) < 0 := ((not_le.mp qq1) :); (lt_irrefl _ (by linear_combination ht + ht' + qq2 : (0 : ℝ) < 0) :)
                                                                            exact Classical.byContradiction qq4))).le⟩
  have hu : (1+t)*V ≤ U ∧ (U:ℝ) ≤ (1+t)*V + 1 := ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by positivity)).le⟩
  refine ⟨U,V,U*V,hv.1,hu.1,?_,?_,?_⟩
  · (set_option backward.isDefEq.respectTransparency false in
     let qq2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have qq3 := RankCircuits.Cash.Rules.realNCeil ((1 + t) * Nat.cast V)
     have qq4 := Eq.trans qq3 (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castIntToNat ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _))
     have qq5 := Eq.trans (RankCircuits.Cash.Rules.realNCeil P) (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castIntToNat ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _))
     have qq6 := @RankCircuits.Cash.Proof.epsL ℝ qq2 (RankCircuits.Cash.Proof.pre (max (Int.cast ⌈P⌉) 0) 1 RankCircuits.Cash.Proof.eps)
     have qq7 := RankCircuits.Cash.Proof.preL (max (Int.cast ⌈(1 + t) * Nat.cast V⌉) 0) _ _ _ 1 qq6
     have qq8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq7 (@Eq.refl Bool true)
     have qq9 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq4 qq5 qq8
     have qq10 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ qq2 U V) qq9
     have qq11 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 (RankCircuits.Cash.Proof.pre (max (Int.cast ⌈(1 + t) * Nat.cast V⌉) 0) 1 (RankCircuits.Cash.Proof.pre (max (Int.cast ⌈P⌉) 0) 1 RankCircuits.Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq12 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) (RankCircuits.Cash.Proof.normNeg _ _ _ qq10 qq11) (@RankCircuits.Cash.Proof.azl ℝ _ _)
     have qq14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq6 rfl
     have qq15 := @RankCircuits.Cash.Proof.epsR ℝ qq2 (RankCircuits.Cash.Proof.pre t 1 RankCircuits.Cash.Proof.eps)
     have qq16 := RankCircuits.Cash.Proof.preR (max (Int.cast ⌈P⌉) 0) _ _ _ 1 qq15
     have qq17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq16 rfl
     have qq18 := @RankCircuits.Cash.Proof.ajs ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (max (Int.cast ⌈P⌉) 0) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
       (RankCircuits.Cash.Proof.pre (max (Int.cast ⌈P⌉) 0) 1 (RankCircuits.Cash.Proof.pre t 1 RankCircuits.Cash.Proof.eps)))
     have qq19 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq14 qq17 qq18
     have qq20 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ t _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ t) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       (@Eq.trans ℝ _ _ _ (RankCircuits.Cash.Rules.realNCeil P) (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castIntToNat ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _))) qq19
     have qq21 := @RankCircuits.Cash.Proof.azl ℝ qq2 RankCircuits.Cash.Proof.z
     have qq22 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 (RankCircuits.Cash.Proof.pre (max (Int.cast ⌈P⌉) 0) 1 (RankCircuits.Cash.Proof.pre t 1 RankCircuits.Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq23 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 (RankCircuits.Cash.Proof.pre (max (Int.cast ⌈P⌉) 0) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq24 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq22 qq23 qq21
     have qq25 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ _ _ qq3 (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castIntToNat ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _)))
       (RankCircuits.Cash.Proof.normNeg _ _ _ qq20 qq24) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have qq26 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq25 (And.left hu)
     have qq27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have qq28 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
     have qq29 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq2 10)
     have qq30 := @RankCircuits.Cash.Proof.epsL ℝ qq2 RankCircuits.Cash.Proof.eps
     have qq31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) qq30 rfl
     have qq32 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq29 qq31
     have qq33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) qq30 rfl
     have qq34 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq32 (@RankCircuits.Cash.Proof.normNat ℝ qq2 10) qq33
     have qq35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) qq30 rfl
     have qq36 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq34 qq35
     have qq37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) qq30 rfl
     have qq38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) qq30 rfl
     have qq39 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) (RankCircuits.Cash.Proof.invConst _ _ _ qq36 qq37) qq38
     have qq40 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 (RankCircuits.Cash.Proof.pre q 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq41 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 q) qq40
     have qq42 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q 1 RankCircuits.Cash.Proof.eps))
     have qq43 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans qq28 qq39) qq41 qq42
     have qq44 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq43 hq'
     have qq45 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨1000000, 0, 0⟩) rfl
     have qq46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) qq30 rfl
     have qq47 := @RankCircuits.Cash.Proof.epsR ℝ qq2 (RankCircuits.Cash.Proof.pre q 1 RankCircuits.Cash.Proof.eps)
     have qq48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) qq47 rfl
     have qq49 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ (RankCircuits.Cash.Proof.pre q 1 RankCircuits.Cash.Proof.eps))
     have qq50 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq46 qq48 qq49
     have qq51 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq44 qq45 qq50
     have qq52 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq21
     have qq53 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre t 1 RankCircuits.Cash.Proof.eps))
     have qq54 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 t) qq52 qq53
     have qq55 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq54 ht
     have qq56 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq51 qq55 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have qq57 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q 1 RankCircuits.Cash.Proof.eps))
     have qq58 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 q) qq52 qq57
     have qq59 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq58 hq
     have qq60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) qq47 rfl
     have qq61 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq59 qq45 qq60
     have qq62 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq56 qq61 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
       (@RankCircuits.Cash.Proof.azr ℝ _ _))
     have qq63 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 (RankCircuits.Cash.Proof.pre P 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq64 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 P) qq63
     have qq65 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ _ _ (RankCircuits.Cash.Rules.realNCeil P) (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castIntToNat ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _))) qq64
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have qq66 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq65 (And.left hv)
     have qq67 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq55 qq66 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have qq68 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 (RankCircuits.Cash.Proof.pre t 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq69 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 t) qq68
     have qq70 := @RankCircuits.Cash.Proof.ajs ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre P 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
       (RankCircuits.Cash.Proof.pre t 1 RankCircuits.Cash.Proof.eps))
     have qq71 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 P) qq69 qq70
     have qq72 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq71 ht'
     have qq73 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq67 qq72 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ qq68 (@RankCircuits.Cash.Proof.azl ℝ _ _))
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
     have qq74 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq62 qq73 qq19
     have qq75 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq26 qq74 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _
       (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) qq21) (@RankCircuits.Cash.Proof.azl ℝ _ _))
     have qq76 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq75 qq73 qq8
     have qq78 := fun (qq1 : @Not (@LT.lt ℝ _ 0 (Nat.cast (U * V)))) => have qq13 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq12 (RankCircuits.Cash.Proof.negLT _ _ _ qq1) :);
       have qq77 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq13 qq76 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) :); (RankCircuits.Cash.Proof.hfalse qq77 :)
     exact Classical.byContradiction qq78)
  · have p : 1 ≤ P := by (set_option backward.isDefEq.respectTransparency false in
                          let qq2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                          have qq3 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 (RankCircuits.Cash.Proof.pre P 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have qq4 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 P) qq3
                          have qq5 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                            (RankCircuits.Cash.Proof.pre P 1 RankCircuits.Cash.Proof.eps))
                          have qq6 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) qq4 qq5
                          have qq8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                          have qq9 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
                          have qq10 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq2 10)
                          have qq11 := @RankCircuits.Cash.Proof.epsL ℝ qq2 RankCircuits.Cash.Proof.eps
                          have qq12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) qq11 rfl
                          have qq13 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq10 qq12
                          have qq14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) qq11 rfl
                          have qq15 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq13 (@RankCircuits.Cash.Proof.normNat ℝ qq2 10) qq14
                          have qq16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) qq11 rfl
                          have qq17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq15 qq16
                          have qq18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) qq11 rfl
                          have qq19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) qq11 rfl
                          have qq20 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) (RankCircuits.Cash.Proof.invConst _ _ _ qq17 qq18) qq19
                          let qq21 := RankCircuits.Cash.Proof.pre q 1 RankCircuits.Cash.Proof.eps
                          have qq22 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have qq23 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 q) qq22
                          let qq24 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq21
                          have qq25 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) qq24
                          have qq26 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans qq9 qq20) qq23 qq25
                          have qq27 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq26 hq'
                          have qq28 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨999999000000, 0, 0⟩) rfl
                          have qq29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨999999000000, 0, 0⟩) (⟨999999, 0, 0⟩) qq11 rfl
                          have qq30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨999999000000, 0, 0⟩) (⟨0, 999999000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq21) rfl
                          have qq31 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨999999, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 999999000000, 0⟩ qq21)
                          have qq32 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq29 qq30 qq31
                          have qq33 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq27 qq28 qq32
                          have qq35 := @RankCircuits.Cash.Proof.azl ℝ qq2 RankCircuits.Cash.Proof.z
                          have qq36 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq35
                          let qq37 := RankCircuits.Cash.Proof.pre q⁻¹ 1 RankCircuits.Cash.Proof.eps
                          have qq38 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq37)
                          have qq39 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 (q⁻¹)) qq36 qq38
                          have qq41 := fun (qq34 : 0 < q⁻¹) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq39 qq34
                          have qq43 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq23 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq24)
                          have qq45 := fun (qq42 : q ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq43 qq42
                          have qq46 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ qq2 q)
                          have qq48 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq35
                          have qq49 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq21)
                          have qq50 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 q) qq48 qq49
                          have qq51 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq50 hq
                          have qq52 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have qq54 := fun (qq47 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge qq24) => have qq53 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq47 qq51 qq52 :); (RankCircuits.Cash.Proof.hfalse qq53 :)
                          have qq55 := Or.resolve_right (Or.imp qq41 qq45 (And.left (And.right qq46))) qq54
                          have qq56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq37) rfl
                          have qq57 := RankCircuits.Cash.Proof.preL q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq37)
                          have qq58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) qq57 rfl
                          have qq59 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq56 qq58 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have qq60 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨1000000, 0, 0⟩) rfl
                          have qq61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) qq11 rfl
                          have qq62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq21) rfl
                          have qq63 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq21)
                          have qq64 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq61 qq62 qq63
                          have qq65 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq27 qq60 qq64
                          have qq66 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq65 qq55 qq59
                          have qq67 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 (q⁻¹)) qq56
                          have qq68 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq2 1 q) qq67
                          have qq69 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have qq70 := @RankCircuits.Cash.Proof.ajs ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre P 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq37)
                          have qq71 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 P) (RankCircuits.Cash.Proof.normNeg _ _ _ qq68 qq69) qq70
                          have qq72 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq71 hP
                          have qq73 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq66 qq72 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ qq69 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            (@RankCircuits.Cash.Proof.azl ℝ _ _))
                          have qq74 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq33 qq73 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
                            (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                          have qq77 := fun (qq75 : q = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq43 qq75
                          have qq79 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 (RankCircuits.Cash.Proof.pre q 1 qq37) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have qq80 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normMul ℝ _ q _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 q) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 (q⁻¹))
                            (@RankCircuits.Cash.Proof.mLeaf ℝ _ qq21 qq37 _ _ _ _ qq57 rfl)) qq79
                          have qq81 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q 1 qq37))
                          have qq82 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) qq80 qq81
                          have qq84 := fun (qq78 : q * q⁻¹ = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq82 qq78
                          have qq85 := Or.imp qq77 qq84 (And.right (And.right (And.right qq46)))
                          have qq88 := fun (qq86 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq qq24) => have qq87 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq86 qq51 qq52 :); (RankCircuits.Cash.Proof.hfalse qq87 :)
                          have qq89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1000000, 0⟩) qq11 rfl
                          have qq90 := @RankCircuits.Cash.Proof.epsR ℝ qq2 (RankCircuits.Cash.Proof.pre q 1 qq37)
                          have qq91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) qq90 rfl
                          have qq92 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq89 qq91 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have qq93 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left qq85 qq88) qq92
                          have qq94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999999000000, 0, 0⟩) (⟨999999000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq21) rfl
                          have qq95 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq51 qq28 qq94
                          have qq96 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq93 qq95 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                          have qq97 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 RankCircuits.Cash.Proof.eps (⟨999999, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1, 0⟩) rfl
                          have qq98 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                            (RankCircuits.Cash.Proof.pre P 1 RankCircuits.Cash.Proof.eps))
                          have qq99 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 (RankCircuits.Cash.Proof.pre q 1 qq37) (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                          have qq100 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq21 (⟨0, 999999000000, 0⟩) (⟨999999000000, 0, 0⟩) rfl
                          have qq101 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre P 1 RankCircuits.Cash.Proof.eps))
                          have qq102 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq100 qq101
                          have qq103 := @RankCircuits.Cash.Proof.azl ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre P 1 RankCircuits.Cash.Proof.eps))
                          have qq104 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq99 qq102 qq103
                          have qq105 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq97 qq104 qq98
                          have qq106 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq74 qq96 qq105
                          have qq107 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have qq108 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 (RankCircuits.Cash.Proof.pre P 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have qq109 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq107 qq108 qq35
                          have qq111 := fun (qq1 : ¬1 ≤ P) => have qq7 := (@RankCircuits.Cash.Proof.certify _ qq2 RankCircuits.Cash.Proof.Kind.gt _ _ _ qq6 (RankCircuits.Cash.Proof.negLE _ _ _ qq1) :);
                            have qq110 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq7 qq106 qq109 :); (RankCircuits.Cash.Proof.hfalse qq110 :)
                          exact Classical.byContradiction qq111)
    rw [Nat.cast_mul]
    rw [show P^8 = P^4*P^2*P^2 by ring]
    have vv : V ≤ P^2 := by (set_option backward.isDefEq.respectTransparency false in
                             let qq2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                             let qq3 := RankCircuits.Cash.Proof.pre P 1 RankCircuits.Cash.Proof.eps
                             have qq4 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq3) rfl
                             have qq5 := @RankCircuits.Cash.Proof.epsL ℝ qq2 RankCircuits.Cash.Proof.eps
                             have qq6 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB P _ _ _ 1 1 qq5) rfl
                             let qq7 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq3
                             have qq8 := @RankCircuits.Cash.Proof.ajs ℝ qq2 qq7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre P 2 RankCircuits.Cash.Proof.eps))
                             have qq9 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq4 qq6 qq8
                             have qq10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq5 rfl
                             have qq11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq3) rfl
                             have qq12 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq7
                             have qq13 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq10 qq11 qq12
                             have qq14 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                               (RankCircuits.Cash.Proof.pre P 2 RankCircuits.Cash.Proof.eps))
                             have qq15 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq3 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                             have qq16 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq14 qq15 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have qq17 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq13 qq9 qq16
                             have qq18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                             have qq19 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
                             have qq20 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq2 10)
                             have qq21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) qq5 rfl
                             have qq22 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq20 qq21
                             have qq23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) qq5 rfl
                             have qq24 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq22 (@RankCircuits.Cash.Proof.normNat ℝ qq2 10) qq23
                             have qq25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) qq5 rfl
                             have qq26 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq24 qq25
                             have qq27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) qq5 rfl
                             have qq28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) qq5 rfl
                             have qq29 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) (RankCircuits.Cash.Proof.invConst _ _ _ qq26 qq27) qq28
                             let qq30 := RankCircuits.Cash.Proof.pre q 1 RankCircuits.Cash.Proof.eps
                             have qq31 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have qq32 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 q) qq31
                             let qq33 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq30
                             have qq34 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) qq33
                             have qq35 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans qq19 qq29) qq32 qq34
                             have qq36 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq35 hq'
                             have qq37 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨999998000000, 0, 0⟩) rfl
                             have qq38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨999998000000, 0, 0⟩) (⟨999998, 0, 0⟩) qq5 rfl
                             have qq39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨999998000000, 0, 0⟩) (⟨0, 999998000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq30) rfl
                             have qq40 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨999998, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 999998000000, 0⟩ qq30)
                             have qq41 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq38 qq39 qq40
                             have qq42 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq36 qq37 qq41
                             let qq43 := RankCircuits.Cash.Proof.pre q⁻¹ 1 RankCircuits.Cash.Proof.eps
                             have qq44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq43) rfl
                             have qq45 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 (q⁻¹)) qq44
                             have qq46 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq2 1 q) qq45
                             have qq47 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             let qq48 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq3
                             have qq49 := @RankCircuits.Cash.Proof.ajs ℝ qq2 qq48 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq43)
                             have qq50 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 P) (RankCircuits.Cash.Proof.normNeg _ _ _ qq46 qq47) qq49
                             have qq51 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq50 hP
                             let qq53 : ℝ := Int.cast ⌈P⌉
                             let qq54 := max qq53 0
                             let qq55 := RankCircuits.Cash.Proof.pre qq54 1 RankCircuits.Cash.Proof.eps
                             have qq56 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have qq57 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 qq54) qq56
                             let qq58 := RankCircuits.Cash.Proof.pre qq53 1 RankCircuits.Cash.Proof.eps
                             let qq59 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq55
                             have qq60 := @RankCircuits.Cash.Proof.ajs ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq58) qq59
                             have qq61 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 qq53) qq57 qq60
                             have qq63 := fun (qq52 : qq54 = qq53) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq61 qq52
                             have qq65 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq57 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq59)
                             have qq67 := fun (qq64 : qq54 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq65 qq64
                             have qq68 := And.right (@RankCircuits.Cash.Rules.max_rule ℝ qq2 qq53 0)
                             have qq70 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have qq71 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 P) qq70
                             have qq72 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.realNCeil P) (@Eq.trans ℝ _ qq54 _ (@RankCircuits.Cash.Rules.castIntToNat ℝ _ _)
                               (@RankCircuits.Cash.Proof.normAtom ℝ qq2 qq54))) qq71 (@RankCircuits.Cash.Proof.aj ℝ _ _ qq7)
                             have qq73 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq72 (And.left hv)
                             have qq74 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨1000000, 0, 0⟩) rfl
                             have qq75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) qq5 rfl
                             have qq76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq30) rfl
                             let qq77 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq30
                             have qq78 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq77
                             have qq79 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq75 qq76 qq78
                             have qq80 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq36 qq74 qq79
                             let qq81 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq55
                             have qq82 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq81
                             have qq83 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq81) (RankCircuits.Cash.Proof.node qq7 qq77)
                             have qq84 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq82 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq77 qq7) qq83
                             have qq85 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq80 qq73 qq84
                             have qq86 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have qq87 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) qq86
                             have qq88 := @RankCircuits.Cash.Proof.ajs ℝ qq2 qq48 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                             have qq89 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 P) qq87 qq88
                             have qq90 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq89 p
                             have qq91 := @RankCircuits.Cash.Proof.azl ℝ qq2 RankCircuits.Cash.Proof.z
                             have qq92 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq91
                             have qq93 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq30)
                             have qq94 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 q) qq92 qq93
                             have qq95 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq94 hq
                             have qq96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq30) rfl
                             have qq97 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq95 qq74 qq96
                             have qq98 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq90 qq97 (@RankCircuits.Cash.Proof.left1 ℝ _ _ qq48 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ qq48 _)
                               (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                             have qq99 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq85 qq98 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ qq81 _ qq81
                               (@RankCircuits.Cash.Proof.left0 ℝ _ _ qq81 _ _ qq81 qq86 (@RankCircuits.Cash.Proof.azl ℝ _ qq81)) (@RankCircuits.Cash.Proof.both ℝ _ qq7 qq77 qq48 _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq3 _ _ rfl)
                               (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq30 _ _ rfl) qq91) (@RankCircuits.Cash.Proof.azr ℝ _ qq81))
                             have qq100 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have qq102 := fun (qq69 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq qq59) => have qq101 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq69 qq99 qq100 :);
                               (RankCircuits.Cash.Proof.hfalse qq101 :)
                             have qq103 := Or.resolve_right (Or.imp qq63 qq67 (And.right qq68)) qq102
                             have qq104 := Eq.trans (@RankCircuits.Cash.Rules.castIntToNat ℝ qq2 ⌈P⌉) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 qq54)
                             have qq105 := Eq.trans (RankCircuits.Cash.Rules.realNCeil P) qq104
                             have qq106 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 P)
                             have qq107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB P _ _ _ 1 1 qq5) rfl
                             have qq108 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq106 qq107
                             have qq109 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 (RankCircuits.Cash.Proof.pre P 2 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have qq110 := RankCircuits.Cash.Proof.normNeg _ _ _ qq108 qq109
                             let qq111 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre P 2 RankCircuits.Cash.Proof.eps)
                             have qq112 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq105 qq110 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq81 qq111)
                             have qq118 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq32 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq33)
                             have qq120 := fun (qq117 : q = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq118 qq117
                             let qq122 := RankCircuits.Cash.Proof.pre q 1 qq43
                             have qq123 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq122 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have qq124 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normMul ℝ _ q _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 q) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 (q⁻¹))
                               (@RankCircuits.Cash.Proof.mLeaf ℝ _ qq30 qq43 _ _ _ _ (@RankCircuits.Cash.Proof.preL ℝ _ q _ qq43 qq43 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq43)) rfl)) qq123
                             have qq125 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) qq124 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have qq127 := fun (qq121 : q * q⁻¹ = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq125 qq121
                             have qq128 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ qq2 q)
                             have qq129 := Or.imp qq120 qq127 (And.right (And.right (And.right qq128)))
                             have qq131 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have qq133 := fun (qq130 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq qq33) => have qq132 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq130 qq95 qq131 :);
                               (RankCircuits.Cash.Proof.hfalse qq132 :)
                             have qq134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1000000, 0⟩) qq5 rfl
                             have qq135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq122) rfl
                             have qq136 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq134 qq135 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have qq137 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left qq129 qq133) qq136
                             have qq138 := @RankCircuits.Cash.Proof.ajs ℝ qq2 qq48 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                             have qq139 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 P) (@RankCircuits.Cash.Proof.normOne ℝ qq2) qq138
                             have qq140 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have qq141 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 qq53) qq140
                             let qq142 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq58
                             have qq143 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node qq142 qq48)
                             have qq144 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq48 qq142) qq143
                             have qq145 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq139 qq141 qq144
                             have qq146 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq145 (And.right (RankCircuits.Cash.Rules.realCeil P))
                             have qq148 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq91
                             let qq149 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq43
                             have qq150 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 (q⁻¹)) qq148 (@RankCircuits.Cash.Proof.azr ℝ qq2 qq149)
                             have qq152 := fun (qq147 : 0 < q⁻¹) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq150 qq147
                             have qq155 := fun (qq153 : q ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq118 qq153
                             have qq158 := fun (qq156 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge qq33) => have qq157 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq156 qq95 qq131 :);
                               (RankCircuits.Cash.Proof.hfalse qq157 :)
                             have qq159 := Or.resolve_right (Or.imp qq152 qq155 (And.left (And.right qq128))) qq158
                             have qq160 := RankCircuits.Cash.Proof.preL q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq43)
                             have qq161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) qq160 rfl
                             have qq162 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq44 qq161 (@RankCircuits.Cash.Proof.aj ℝ _ qq149 _)
                             have qq163 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq80 qq159 qq162
                             have qq164 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999998000000, 0, 0⟩) (⟨999998000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq30) rfl
                             have qq165 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq95 qq37 qq164
                             have qq166 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq163 qq165 (@RankCircuits.Cash.Proof.left1 ℝ _ qq149 _ _ _ _
                               (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ qq149 _))
                             have qq167 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq149
                             have qq168 := @RankCircuits.Cash.Proof.aj ℝ qq2 qq48 (RankCircuits.Cash.Proof.leaf ⟨999998000000, 0, 0⟩ qq30)
                             let qq169 := RankCircuits.Cash.Proof.node qq48 (RankCircuits.Cash.Proof.leaf ⟨999998000000, 0, 0⟩ qq30)
                             have qq170 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq168 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq142 qq169)
                             let qq171 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq122
                             let qq172 := RankCircuits.Cash.Proof.node qq142 qq169
                             have qq173 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq170 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq171 qq172)
                             have qq174 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq149) (RankCircuits.Cash.Proof.node qq171 qq172)
                             have qq175 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq167 qq173 qq174
                             have qq176 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq146 qq166 qq175
                             have qq177 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 RankCircuits.Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 999999, 0⟩) rfl
                             have qq178 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 999999, 0⟩ RankCircuits.Cash.Proof.eps) qq149
                             have qq179 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq177 qq178
                             have qq180 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq122 (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                             have qq181 := @RankCircuits.Cash.Proof.right0 ℝ _ qq171 qq172 (RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ qq122) RankCircuits.Cash.Proof.z qq172 qq180 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq172)
                             have qq182 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 999999, 0⟩ RankCircuits.Cash.Proof.eps) qq149) qq172
                             have qq183 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq179 qq181 qq182
                             have qq184 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq137 qq176 qq183
                             have qq185 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 RankCircuits.Cash.Proof.eps (⟨999998, 0, 0⟩) (⟨0, 999999, 0⟩) (⟨0, 1, 0⟩) rfl
                             have qq186 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have qq187 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq186 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq111)
                             have qq188 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq111
                             have qq189 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq185 qq187 qq188
                             have qq190 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq3 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have qq191 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq30 (⟨0, 999998000000, 0⟩) (⟨999998000000, 0, 0⟩) rfl
                             let qq192 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq3
                             have qq193 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq190 qq191 (@RankCircuits.Cash.Proof.azr ℝ qq2 qq192)
                             have qq194 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq140 qq193 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq192)
                             have qq195 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq111) qq192
                             have qq196 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq189 qq194 qq195
                             have qq199 := fun (qq1 : (¬Nat.cast V ≤ P ^ 2 :)) => have qq113 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq112 (RankCircuits.Cash.Proof.negLE _ _ _ qq1) :);
                               have qq114 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq103 qq113 (@RankCircuits.Cash.Proof.left0 ℝ _ qq59 _ _ qq111 _ (@RankCircuits.Cash.Proof.right0 ℝ _ qq81 qq111 qq59 _ qq111 qq100
                               (@RankCircuits.Cash.Proof.azl ℝ _ qq111)) (@RankCircuits.Cash.Proof.aj ℝ _ qq111 _)) :); have qq115 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq51 qq114
                               (@RankCircuits.Cash.Proof.both ℝ _ _ qq48 qq111 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ qq111) (@RankCircuits.Cash.Proof.ajs ℝ _ qq48 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                               have qq116 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq42 qq115 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                               (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.right1 ℝ _ _ qq48 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ qq48) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                               (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have qq197 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq116 qq184 qq196 :);
                               have qq198 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.hsq _ _ qq17) qq197 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ qq192 _ _ _
                               (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ qq111 _ _ _ qq86 qq109 qq91) (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq3 _ _ rfl) qq91) :); (RankCircuits.Cash.Proof.hfalse qq198 :)
                             exact Classical.byContradiction qq199)
    have uu : U ≤ P^4 := by
      rw [show P^4 = (P^2)^2 by ring]
      (set_option backward.isDefEq.respectTransparency false in
       let qq2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       let qq3 : ℝ := Int.cast ⌈P⌉
       let qq4 := max qq3 0
       have qq5 := Eq.trans (@RankCircuits.Cash.Rules.castIntToNat ℝ qq2 ⌈P⌉) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 qq4)
       have qq6 := Eq.trans (RankCircuits.Cash.Rules.realNCeil P) qq5
       let qq7 := RankCircuits.Cash.Proof.pre qq4 1 RankCircuits.Cash.Proof.eps
       have qq8 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq9 := @RankCircuits.Cash.Proof.normNeg _ qq2 _ _ _ qq6 qq8
       have qq10 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ P _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ P) (@RankCircuits.Cash.Proof.normOne ℝ _) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) qq9
         (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       have qq11 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq10 (And.right hv)
       have qq12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
       have qq13 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
       have qq14 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq2 10)
       have qq15 := @RankCircuits.Cash.Proof.epsL ℝ qq2 RankCircuits.Cash.Proof.eps
       have qq16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) qq15 rfl
       have qq17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq14 qq16
       have qq18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) qq15 rfl
       have qq19 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq17 (@RankCircuits.Cash.Proof.normNat ℝ qq2 10) qq18
       have qq20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) qq15 rfl
       have qq21 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq19 qq20
       have qq22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) qq15 rfl
       have qq23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) qq15 rfl
       have qq24 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) (RankCircuits.Cash.Proof.invConst _ _ _ qq21 qq22) qq23
       let qq25 := RankCircuits.Cash.Proof.pre q 1 RankCircuits.Cash.Proof.eps
       have qq26 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq27 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 q) qq26
       let qq28 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq25
       have qq29 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) qq28
       have qq30 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans qq13 qq24) qq27 qq29
       have qq31 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq30 hq'
       have qq32 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨499997500000, 0, 0⟩) rfl
       have qq33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨499997500000, 0, 0⟩) (⟨999995, 0, 1⟩) qq15 rfl
       have qq34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨499997500000, 0, 0⟩) (⟨0, 499997500000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq25) rfl
       let qq35 := RankCircuits.Cash.Proof.leaf ⟨0, 499997500000, 0⟩ qq25
       have qq36 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨999995, 0, 1⟩ RankCircuits.Cash.Proof.eps) qq35
       have qq37 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq33 qq34 qq36
       have qq38 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq31 qq32 qq37
       have qq39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq4 _ _ _ 1 1 qq15) rfl
       have qq40 := @RankCircuits.Cash.Proof.preR ℝ _ P qq7 RankCircuits.Cash.Proof.eps qq7 2 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq7)
       have qq41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq40 (@Eq.refl Bool true)
       let qq42 := RankCircuits.Cash.Proof.pre qq4 2 RankCircuits.Cash.Proof.eps
       let qq43 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq42
       let qq44 := RankCircuits.Cash.Proof.pre P 2 qq7
       let qq45 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq44
       have qq46 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq39 qq41 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq43 qq45)
       have qq47 := @RankCircuits.Cash.Proof.preL ℝ _ P RankCircuits.Cash.Proof.eps qq7 qq7 2 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq7)
       have qq48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq47 (@Eq.refl Bool true)
       have qq49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB P _ _ _ 2 2 qq15) rfl
       let qq50 := RankCircuits.Cash.Proof.pre P 4 RankCircuits.Cash.Proof.eps
       let qq51 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq50
       let qq52 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq7
       let qq53 := RankCircuits.Cash.Proof.pre P 2 RankCircuits.Cash.Proof.eps
       let qq54 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq53
       have qq55 := @RankCircuits.Cash.Proof.mulR ℝ _ qq52 qq54 qq54 qq45 qq51 (RankCircuits.Cash.Proof.node qq51 qq45) qq48 qq49 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq45 qq51)
       have qq56 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq44 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
       have qq57 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq43 qq51) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq44)
       have qq58 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq2 qq43 qq51) qq56 qq57
       have qq59 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq46 qq55 qq58
       have qq60 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨1, 0, 1⟩) rfl
       have qq61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq44) (@Eq.refl Bool true)
       have qq62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq42) (@Eq.refl Bool true)
       have qq63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq50) rfl
       let qq64 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq42
       let qq65 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq50
       have qq66 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq62 qq63 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq64 qq65)
       have qq67 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq64 qq65) qq45
       have qq68 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq66 qq61 qq67
       have qq69 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.hsq _ _ qq59) qq60 qq68
       have qq72 := fun (qq70 : qq4 = qq3) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ qq3 qq4 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ qq3)
         (@RankCircuits.Cash.Proof.normNeg ℝ _ qq4 qq52 _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 qq4) qq8) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) qq70
       have qq75 := fun (qq73 : qq4 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ qq4 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _)
         (@RankCircuits.Cash.Proof.normNeg ℝ _ qq4 qq52 _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 qq4) qq8) (@RankCircuits.Cash.Proof.azl ℝ _ _)) qq73
       have qq76 := And.right (@RankCircuits.Cash.Rules.max_rule ℝ qq2 qq3 0)
       let qq78 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq7
       let qq79 := RankCircuits.Cash.Proof.pre P 1 RankCircuits.Cash.Proof.eps
       have qq80 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq81 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 P) qq80
       let qq82 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq79
       have qq83 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq6 qq81 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq52 qq82)
       have qq84 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq83 (And.left hv)
       have qq85 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨1000000, 0, 0⟩) rfl
       have qq86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) qq15 rfl
       have qq87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq25) rfl
       let qq88 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq25
       have qq89 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq88
       have qq90 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq86 qq87 qq89
       have qq91 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq31 qq85 qq90
       have qq92 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq52
       let qq93 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq52
       let qq94 := RankCircuits.Cash.Proof.node qq82 qq88
       have qq95 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq92 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq88 qq82) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq93 qq94)
       have qq96 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq91 qq84 qq95
       have qq97 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq98 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) qq97
       let qq99 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq79
       have qq100 := @RankCircuits.Cash.Proof.ajs ℝ qq2 qq99 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
       have qq101 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 P) qq98 qq100
       have qq102 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq101 p
       have qq103 := @RankCircuits.Cash.Proof.azl ℝ qq2 RankCircuits.Cash.Proof.z
       have qq104 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq103
       have qq105 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq25)
       have qq106 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 q) qq104 qq105
       have qq107 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq106 hq
       have qq108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq25) rfl
       have qq109 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq107 qq85 qq108
       have qq110 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq102 qq109 (@RankCircuits.Cash.Proof.left1 ℝ _ _ qq99 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ qq99 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       have qq111 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq96 qq110 (@RankCircuits.Cash.Proof.both ℝ _ qq93 qq94 _ _ qq52 _ qq52
         (@RankCircuits.Cash.Proof.left0 ℝ _ _ qq52 _ _ qq52 qq97 (@RankCircuits.Cash.Proof.azl ℝ _ qq52)) (@RankCircuits.Cash.Proof.both ℝ _ qq82 qq88 qq99 _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq79 _ _ (@Eq.refl Bool true))
         (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq25 _ _ (@Eq.refl Bool true)) qq103) (@RankCircuits.Cash.Proof.azr ℝ _ qq52))
       have qq112 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have qq114 := fun (qq77 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq qq78) => have qq113 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq77 qq111 qq112 :);
         (RankCircuits.Cash.Proof.hfalse qq113 :)
       have qq115 := Or.resolve_right (Or.imp qq72 qq75 (And.right qq76)) qq114
       have qq116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq7) rfl
       let qq117 := RankCircuits.Cash.Proof.pre qq3 1 RankCircuits.Cash.Proof.eps
       have qq118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq117) rfl
       let qq119 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq117
       have qq120 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq116 qq118 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq52 qq119)
       have qq121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq7) rfl
       let qq122 := RankCircuits.Cash.Proof.pre t 1 RankCircuits.Cash.Proof.eps
       have qq123 := RankCircuits.Cash.Proof.preL qq4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq122)
       have qq124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq123 rfl
       let qq125 := RankCircuits.Cash.Proof.pre qq4 1 qq122
       let qq126 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq125
       have qq127 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq121 qq124 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq52 qq126)
       have qq128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq117) rfl
       have qq129 := RankCircuits.Cash.Proof.preR t _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq117)
       have qq130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq129 rfl
       have qq131 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq128 qq130 (@RankCircuits.Cash.Proof.ajs ℝ _ qq119 _)
       let qq132 := RankCircuits.Cash.Proof.pre t 1 qq117
       let qq133 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq132
       have qq134 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq133 qq52) (RankCircuits.Cash.Proof.node qq119 qq126)
       have qq135 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq52 qq133) (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq126 qq119) qq134
       have qq136 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq127 qq131 qq135
       have qq137 := RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ qq115 qq120) qq136
       have qq138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq132) rfl
       have qq139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq7) rfl
       let qq140 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq132
       let qq141 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq7
       have qq142 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq138 qq139 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq140 qq141)
       have qq143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq117) rfl
       have qq144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq125) (@Eq.refl Bool true)
       let qq145 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq117
       let qq146 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq125
       have qq147 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq143 qq144 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq145 qq146)
       let qq148 := RankCircuits.Cash.Proof.node qq145 qq146
       have qq149 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq140 qq141) qq148
       have qq150 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq142 qq147 qq149
       let qq151 := RankCircuits.Cash.Proof.node qq65 qq140
       have qq152 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq2 qq65 qq140) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq151 qq141)
       let qq153 := RankCircuits.Cash.Proof.node qq151 qq141
       have qq154 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq152 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq64 qq153)
       let qq155 := RankCircuits.Cash.Proof.node qq64 qq153
       have qq156 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq154 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq155 qq45)
       have qq157 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq155 qq45) qq148
       have qq158 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq156 qq157
       have qq159 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq69 (RankCircuits.Cash.Proof.heqMul _ _ _ qq137 qq150) qq158
       have qq160 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq7 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
       let qq161 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq7
       have qq162 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq160 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq151 qq161)
       let qq163 := RankCircuits.Cash.Proof.node qq151 qq161
       have qq164 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq162 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq64 qq163)
       let qq165 := RankCircuits.Cash.Proof.node qq64 qq163
       have qq166 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq164 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq165 qq45)
       have qq167 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq117 (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) rfl
       let qq168 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq117
       have qq169 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq167 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq168 qq146)
       have qq170 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq165 qq45) (RankCircuits.Cash.Proof.node qq168 qq146)
       have qq171 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq166 qq169 qq170
       have qq172 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq159 qq115 qq171
       have qq173 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq123 rfl
       have qq174 := RankCircuits.Cash.Proof.preR P _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq7)
       have qq175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq174 rfl
       let qq176 := RankCircuits.Cash.Proof.pre P 1 qq7
       let qq177 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq176
       let qq178 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq125
       have qq179 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq175 qq173 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq177 qq178)
       have qq180 := RankCircuits.Cash.Proof.preR P _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq117)
       have qq181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq180 rfl
       have qq182 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq129 rfl
       have qq183 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq181 qq182 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       let qq184 := RankCircuits.Cash.Proof.pre P 1 qq117
       have qq185 := @RankCircuits.Cash.Proof.ajs ℝ qq2 (RankCircuits.Cash.Proof.node qq178 qq177) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq132) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq184))
       have qq186 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq179 qq183 qq185
       have qq187 := RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ qq115 qq120) qq186
       have qq188 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq132) rfl
       have qq189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq184) rfl
       have qq190 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq188 qq189 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have qq191 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq125) rfl
       have qq192 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq176) (@Eq.refl Bool true)
       let qq193 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq125
       let qq194 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq176
       have qq195 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq191 qq192 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq193 qq194)
       let qq196 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq184
       have qq197 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq132) qq196) (RankCircuits.Cash.Proof.node qq193 qq194)
       have qq198 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq190 qq195 qq197
       have qq199 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq132 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
       have qq200 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq199 (@RankCircuits.Cash.Proof.azr ℝ qq2 qq65)
       have qq201 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq200 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq65 qq161)
       let qq202 := RankCircuits.Cash.Proof.node qq65 qq161
       have qq203 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq201 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq202 qq196)
       let qq204 := RankCircuits.Cash.Proof.node qq202 qq196
       have qq205 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq203 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq64 qq204)
       let qq206 := RankCircuits.Cash.Proof.node qq64 qq204
       have qq207 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq205 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq206 qq45)
       have qq208 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq125 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
       have qq209 := @RankCircuits.Cash.Proof.right0 ℝ _ qq193 qq194 qq146 RankCircuits.Cash.Proof.z qq194 qq208 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq194)
       have qq210 := @RankCircuits.Cash.Proof.left1 ℝ _ qq168 qq146 (RankCircuits.Cash.Proof.node qq193 qq194) qq194 (RankCircuits.Cash.Proof.node qq168 qq194) qq209 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq168 qq194)
       have qq211 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq206 qq45) (RankCircuits.Cash.Proof.node qq168 qq194)
       have qq212 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq207 qq210 qq211
       have qq213 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq172 (RankCircuits.Cash.Proof.heqMul _ _ _ qq187 qq198) qq212
       have qq214 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨999995, 0, 1⟩ RankCircuits.Cash.Proof.eps) qq64
       let qq215 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨999995, 0, 1⟩ RankCircuits.Cash.Proof.eps) qq64
       have qq216 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq214 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq215 qq204)
       let qq217 := RankCircuits.Cash.Proof.node qq215 qq204
       have qq218 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq216 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq217 qq45)
       let qq219 := RankCircuits.Cash.Proof.node qq194 qq35
       have qq220 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq35 qq194) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq168 qq219)
       have qq221 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq217 qq45) (RankCircuits.Cash.Proof.node qq168 qq219)
       have qq222 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq218 qq220 qq221
       have qq223 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq38 qq213 qq222
       let qq224 := RankCircuits.Cash.Proof.pre q⁻¹ 1 RankCircuits.Cash.Proof.eps
       have qq225 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq224) rfl
       have qq226 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 (q⁻¹)) qq225
       have qq227 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq2 1 q) qq226
       have qq228 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq224 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq229 := RankCircuits.Cash.Proof.normNeg _ _ _ qq227 qq228
       let qq230 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq224
       have qq231 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 P) qq229 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq99 qq230)
       have qq232 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq231 hP
       have qq233 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq224) rfl
       have qq234 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq79) rfl
       let qq235 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq224
       have qq236 := @RankCircuits.Cash.Proof.aj ℝ qq2 qq235 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq79)
       have qq237 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq233 qq234 qq236
       have qq238 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq232 qq60 qq237
       have qq239 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨999998000000, 0, 0⟩) rfl
       have qq240 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨999998000000, 0, 0⟩) (⟨999998, 0, 0⟩) qq15 rfl
       have qq241 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨999998000000, 0, 0⟩) (⟨0, 999998000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq25) rfl
       let qq242 := RankCircuits.Cash.Proof.leaf ⟨0, 999998000000, 0⟩ qq25
       have qq243 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨999998, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq242
       have qq244 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq240 qq241 qq243
       have qq245 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq31 qq239 qq244
       have qq246 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨999998, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq78
       let qq247 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq117
       have qq248 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨999998, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq78) (RankCircuits.Cash.Proof.node qq247 qq242)
       have qq249 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq246 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq242 qq247) qq248
       have qq250 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq245 qq115 qq249
       have qq251 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq15 rfl
       have qq252 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq79) rfl
       have qq253 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq82
       have qq254 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq251 qq252 qq253
       have qq255 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq79) rfl
       have qq256 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB P _ _ _ 1 1 qq15) rfl
       let qq257 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq53
       have qq258 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq255 qq256 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq82 qq257)
       have qq259 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq257
       have qq260 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq79 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
       have qq261 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq259 qq260 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have qq262 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq254 qq258 qq261
       have qq263 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq232 (RankCircuits.Cash.Proof.hsq _ _ qq262) (@RankCircuits.Cash.Proof.both ℝ _ qq230 qq99 _ _ _ qq82 _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ qq257 qq230 _ _
         (@RankCircuits.Cash.Proof.aj ℝ _ qq230 qq257) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aLeaf ℝ _ qq79 _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.aj ℝ _ _ qq82))
       have qq264 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 RankCircuits.Cash.Proof.eps (⟨999998, 0, 0⟩) (⟨1, 0, 0⟩) (⟨999999, 0, 0⟩) rfl
       have qq265 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨999999, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq78
       let qq266 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨999999, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq78
       have qq267 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨999998, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq78 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
         ⟨999999, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq266 qq264 qq265
       let qq268 := RankCircuits.Cash.Proof.node qq230 qq257
       have qq269 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq267 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq266 qq268)
       let qq270 := RankCircuits.Cash.Proof.node qq82 qq242
       have qq271 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq242 qq82) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq247 qq270)
       have qq272 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq266 qq268) (RankCircuits.Cash.Proof.node qq247 qq270)
       have qq273 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq269 qq271 qq272
       have qq274 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq250 qq263 qq273
       have qq276 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq27 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq28)
       have qq278 := fun (qq275 : q = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq276 qq275
       let qq280 := RankCircuits.Cash.Proof.pre q 1 qq224
       have qq281 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq280 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq282 := RankCircuits.Cash.Proof.preL q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq224)
       have qq283 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq282 rfl
       have qq284 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 q) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 (q⁻¹)) qq283
       have qq285 := RankCircuits.Cash.Proof.normNeg _ _ _ qq284 qq281
       have qq286 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) qq285 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have qq288 := fun (qq279 : q * q⁻¹ = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq286 qq279
       have qq289 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ qq2 q)
       have qq290 := Or.imp qq278 qq288 (And.right (And.right (And.right qq289)))
       have qq292 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have qq294 := fun (qq291 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq qq28) => have qq293 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq291 qq107 qq292 :); (RankCircuits.Cash.Proof.hfalse qq293 :)
       have qq295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1000000, 0⟩) qq15 rfl
       have qq296 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq280) rfl
       have qq297 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq295 qq296 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have qq298 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left qq290 qq294) qq297
       have qq299 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq117 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq300 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 qq3) qq299
       have qq301 := @RankCircuits.Cash.Proof.ajs ℝ qq2 qq99 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
       have qq302 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 P) (@RankCircuits.Cash.Proof.normOne ℝ qq2) qq301
       let qq303 := RankCircuits.Cash.Proof.node qq119 qq99
       have qq304 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq303
       have qq305 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq99 qq119) qq304
       have qq306 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq302 qq300 qq305
       have qq307 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq306 (And.right (RankCircuits.Cash.Rules.realCeil P))
       have qq308 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 RankCircuits.Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 999999, 0⟩) rfl
       let qq309 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ qq280
       let qq310 := RankCircuits.Cash.Proof.node qq309 qq119
       have qq311 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq2 qq309 qq119) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq310 qq99)
       have qq312 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 999999, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node qq310 qq99)
       have qq313 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq308 qq311 qq312
       have qq314 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq298 qq307 qq313
       have qq316 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq103
       let qq317 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq224
       have qq318 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 (q⁻¹)) qq316 (@RankCircuits.Cash.Proof.azr ℝ qq2 qq317)
       have qq320 := fun (qq315 : 0 < q⁻¹) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq318 qq315
       have qq323 := fun (qq321 : q ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq276 qq321
       have qq326 := fun (qq324 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge qq28) => have qq325 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq324 qq107 qq292 :); (RankCircuits.Cash.Proof.hfalse qq325 :)
       have qq327 := Or.resolve_right (Or.imp qq320 qq323 (And.left (And.right qq289))) qq326
       have qq328 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) qq282 rfl
       have qq329 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq225 qq328 (@RankCircuits.Cash.Proof.aj ℝ _ qq317 _)
       have qq330 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq91 qq327 qq329
       have qq331 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999998000000, 0, 0⟩) (⟨999998000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq25) rfl
       have qq332 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq107 qq239 qq331
       have qq333 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq330 qq332 (@RankCircuits.Cash.Proof.left1 ℝ _ qq317 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
         (@RankCircuits.Cash.Proof.aj ℝ _ qq317 _))
       have qq334 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 999999, 0⟩ RankCircuits.Cash.Proof.eps) qq317
       have qq335 := @RankCircuits.Cash.Proof.aj ℝ qq2 qq99 (RankCircuits.Cash.Proof.leaf ⟨999998000000, 0, 0⟩ qq25)
       have qq336 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq280 (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
       have qq337 := @RankCircuits.Cash.Proof.left0 ℝ _ qq309 qq119 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq280) RankCircuits.Cash.Proof.z qq119 qq336 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq119)
       let qq338 := RankCircuits.Cash.Proof.node qq99 (RankCircuits.Cash.Proof.leaf ⟨999998000000, 0, 0⟩ qq25)
       have qq339 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq337 qq335 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq119 qq338)
       have qq340 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 999999, 0⟩ RankCircuits.Cash.Proof.eps) qq317) (RankCircuits.Cash.Proof.node qq119 qq338)
       have qq341 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq334 qq339 qq340
       have qq342 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq314 qq333 qq341
       have qq343 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq79 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have qq344 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq25 (⟨0, 999998000000, 0⟩) (⟨999998000000, 0, 0⟩) rfl
       have qq345 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq343 qq344 qq103
       have qq346 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq299 qq345 qq103
       have qq347 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 RankCircuits.Cash.Proof.eps (⟨999999, 0, 0⟩) (⟨0, 999999, 0⟩) rfl
       have qq348 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨999999, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq78 (RankCircuits.Cash.Proof.leaf
         ⟨0, 999999, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z qq78 qq347 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq78)
       have qq349 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq224 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have qq350 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq349 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq257)
       have qq351 := @RankCircuits.Cash.Proof.both ℝ _ qq266 qq268 (RankCircuits.Cash.Proof.leaf ⟨0, 999999, 0⟩ RankCircuits.Cash.Proof.eps) qq317 qq78 qq257 (RankCircuits.Cash.Proof.node qq78 qq257) qq348 qq350
         (@RankCircuits.Cash.Proof.aj ℝ qq2 qq78 qq257)
       have qq352 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.node qq78 qq257)
       have qq353 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq351 qq346 qq352
       have qq354 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq274 qq342 qq353
       have qq355 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB qq4 _ _ _ 1 1 qq15) rfl
       have qq356 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq40 rfl
       let qq357 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq42
       let qq358 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq44
       have qq359 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq355 qq356 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq357 qq358)
       have qq360 := RankCircuits.Cash.Proof.preL P _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq7)
       have qq361 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq360 rfl
       have qq362 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB P _ _ _ 1 2 qq15) rfl
       let qq363 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre P 3 RankCircuits.Cash.Proof.eps)
       have qq364 := @RankCircuits.Cash.Proof.mulR ℝ _ qq78 qq257 qq82 qq177 qq363 (RankCircuits.Cash.Proof.node qq363 qq177) qq361 qq362 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq177 qq363)
       have qq365 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq357 qq358) (RankCircuits.Cash.Proof.node qq363 qq177)
       have qq366 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq359 qq364 qq365
       have qq367 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq84 qq354 qq366
       have qq368 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq238 qq367 (@RankCircuits.Cash.Proof.both ℝ _ qq235 _ _ _ _ _ _
         (@RankCircuits.Cash.Proof.right1 ℝ _ qq357 qq358 qq235 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ qq235 qq358) (@RankCircuits.Cash.Proof.aj ℝ _ qq357 _)) (@RankCircuits.Cash.Proof.right1 ℝ _ qq363 qq177 _ _ _
         (@RankCircuits.Cash.Proof.ajs ℝ _ _ qq177) (@RankCircuits.Cash.Proof.aj ℝ _ qq363 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       have qq369 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq7) rfl
       have qq370 := RankCircuits.Cash.Proof.preR qq4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq122)
       have qq371 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq370 rfl
       have qq372 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq122) qq52 qq52 qq126 (RankCircuits.Cash.Proof.node qq52 qq126) qq369 qq371
         (@RankCircuits.Cash.Proof.aj ℝ qq2 qq52 qq126)
       have qq373 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ t _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) (@RankCircuits.Cash.Proof.normAtom ℝ _ t)
         (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) qq6 qq372
       have qq374 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ qq373 (@RankCircuits.Cash.Proof.normOne ℝ qq2) (@RankCircuits.Cash.Proof.left0 ℝ _ qq52 qq126 _ qq93 _ (@RankCircuits.Cash.Proof.ajs ℝ _ qq52 _)
         (@RankCircuits.Cash.Proof.aj ℝ _ qq93 qq126))
       let qq375 := (1 + t) * Nat.cast V
       let qq376 : ℝ := Int.cast ⌈qq375⌉
       let qq377 := RankCircuits.Cash.Proof.pre qq376 1 RankCircuits.Cash.Proof.eps
       have qq378 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq377 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq379 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 qq376) qq378
       let qq380 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq377
       have qq381 := @RankCircuits.Cash.Proof.aj ℝ qq2 qq93 (RankCircuits.Cash.Proof.node qq126 qq380)
       have qq382 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq2 qq126 qq380) qq381
       have qq383 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq374 qq379 qq382
       have qq384 := And.right (RankCircuits.Cash.Rules.realCeil qq375)
       have qq385 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq383 qq384
       have qq386 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq15 rfl
       have qq387 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ RankCircuits.Cash.Proof.eps) qq141
       have qq388 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq386 qq139 qq387
       have qq389 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq377) (@Eq.refl Bool true)
       let qq390 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq377
       have qq391 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq144 qq389 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq146 qq390)
       let qq392 := RankCircuits.Cash.Proof.node qq146 qq390
       have qq393 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ RankCircuits.Cash.Proof.eps) qq141) qq392
       have qq394 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq388 qq391 qq393
       have qq395 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq385 qq60 qq394
       have qq396 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨999999000000, 0, 0⟩) rfl
       have qq397 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨999999000000, 0, 0⟩) (⟨999999, 0, 0⟩) qq15 rfl
       have qq398 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨999999000000, 0, 0⟩) (⟨0, 999999000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq25) rfl
       have qq399 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨999999, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 999999000000, 0⟩ qq25)
       have qq400 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq397 qq398 qq399
       have qq401 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq31 qq396 qq400
       have qq402 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨999999, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq230
       have qq403 := @RankCircuits.Cash.Proof.ajs ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 999999000000, 0⟩ qq25) qq99
       have qq404 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq402 qq403 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have qq405 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq401 qq232 qq404
       have qq406 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999999000000, 0, 0⟩) (⟨999999000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq25) rfl
       have qq407 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq107 qq396 qq406
       have qq408 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq330 qq407 (@RankCircuits.Cash.Proof.left1 ℝ _ qq317 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
         (@RankCircuits.Cash.Proof.aj ℝ _ qq317 _))
       have qq409 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps) qq317
       have qq410 := @RankCircuits.Cash.Proof.azl ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨999999000000, 0, 0⟩ qq25)
       have qq411 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq336 qq410
       have qq412 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps) qq317) (RankCircuits.Cash.Proof.leaf ⟨999999000000, 0, 0⟩ qq25)
       have qq413 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq409 qq411 qq412
       have qq414 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq298 qq408 qq413
       have qq415 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 RankCircuits.Cash.Proof.eps (⟨999999, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq416 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
       have qq417 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq415 qq349 qq416
       have qq418 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq25 (⟨0, 999999000000, 0⟩) (⟨999999000000, 0, 0⟩) rfl
       have qq419 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq418 (@RankCircuits.Cash.Proof.azr ℝ qq2 qq99)
       have qq420 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq99
       have qq421 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq417 qq419 qq420
       have qq422 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq405 qq414 qq421
       have qq423 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq15 rfl
       have qq424 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq79) rfl
       have qq425 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq423 qq424 qq253
       have qq426 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq79) rfl
       have qq427 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB P _ _ _ 1 1 qq15) rfl
       have qq428 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq426 qq427 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq82 qq257)
       have qq429 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq425 qq428 qq261
       have qq430 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq422 qq422 qq429
       have qq431 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ qq3 P qq247 qq82 _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 qq3) qq81
         (@RankCircuits.Cash.Proof.aj ℝ _ qq247 qq82)) (And.left (RankCircuits.Cash.Rules.realCeil P))
       have qq432 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq79) rfl
       have qq433 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq118 qq432 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq119 qq99)
       have qq434 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq180 rfl
       have qq435 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB P _ _ _ 1 1 qq15) rfl
       have qq436 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq434 qq435 (@RankCircuits.Cash.Proof.aj ℝ _ _ qq54)
       have qq437 := @RankCircuits.Cash.Proof.ajs ℝ qq2 qq303 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq184) qq54)
       have qq438 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq433 qq436 qq437
       have qq439 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq431 qq102 qq438
       have qq440 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq184) rfl
       have qq441 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq53) rfl
       have qq442 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq440 qq441 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have qq443 := @RankCircuits.Cash.Proof.aj ℝ qq2 qq145 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq79)
       have qq444 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq143 qq234 qq443
       let qq445 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq184
       let qq446 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq53
       have qq447 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq445 qq446) (RankCircuits.Cash.Proof.node qq145 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq79))
       have qq448 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq442 qq444 qq447
       have qq449 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq439 qq60 qq448
       have qq450 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq445
       have qq451 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq53 (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
       let qq452 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq445
       let qq453 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq53
       have qq454 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq450 qq451 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq452 qq453)
       have qq455 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq79 (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 3, 1⟩) rfl
       let qq456 := RankCircuits.Cash.Proof.leaf ⟨0, 3, 1⟩ qq79
       have qq457 := @RankCircuits.Cash.Proof.right1 ℝ _ qq145 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq79) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq79) qq456 (RankCircuits.Cash.Proof.node qq145 qq456) qq455
         (@RankCircuits.Cash.Proof.aj ℝ qq2 qq145 qq456)
       have qq458 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq452 qq453) (RankCircuits.Cash.Proof.node qq145 qq456)
       have qq459 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq454 qq457 qq458
       have qq460 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq430 qq449 qq459
       have qq461 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 RankCircuits.Cash.Proof.eps (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) rfl
       let qq462 := RankCircuits.Cash.Proof.node qq141 qq445
       have qq463 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨3, 0, 1⟩ RankCircuits.Cash.Proof.eps) qq462
       have qq464 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq461 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq141 qq445) qq463
       let qq465 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨3, 0, 1⟩ RankCircuits.Cash.Proof.eps) qq462
       have qq466 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq464 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq465 qq453)
       let qq467 := RankCircuits.Cash.Proof.node qq392 qq456
       have qq468 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq2 qq392 qq456) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq145 qq467)
       have qq469 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq465 qq453) (RankCircuits.Cash.Proof.node qq145 qq467)
       have qq470 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq466 qq468 qq469
       have qq471 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq395 qq460 qq470
       have qq472 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq79 (⟨1, 0, 1⟩) (⟨0, 3, 1⟩) (⟨0, 1, 0⟩) rfl
       let qq473 := RankCircuits.Cash.Proof.node qq146 qq177
       have qq474 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq177 qq146) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq473 qq390)
       let qq475 := RankCircuits.Cash.Proof.node qq473 qq390
       have qq476 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq474 qq472 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq475 qq82)
       let qq477 := RankCircuits.Cash.Proof.node qq363 qq145
       let qq478 := RankCircuits.Cash.Proof.node qq475 qq82
       have qq479 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq2 qq363 qq145) qq476 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq477 qq478)
       have qq480 := @RankCircuits.Cash.Proof.ajs ℝ qq2 qq357 (RankCircuits.Cash.Proof.leaf ⟨3, 0, 1⟩ RankCircuits.Cash.Proof.eps)
       let qq481 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨3, 0, 1⟩ RankCircuits.Cash.Proof.eps) qq357
       have qq482 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq480 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq481 qq462)
       let qq483 := RankCircuits.Cash.Proof.node qq235 qq358
       let qq484 := RankCircuits.Cash.Proof.node qq481 qq462
       let qq485 := RankCircuits.Cash.Proof.node qq483 qq453
       have qq486 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq482 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq483 qq453) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq484 qq485)
       have qq487 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq484 qq485) (RankCircuits.Cash.Proof.node qq477 qq478)
       have qq488 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq486 qq479 qq487
       have qq489 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq368 qq471 qq488
       have qq490 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq7 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
       have qq491 := @RankCircuits.Cash.Proof.left1 ℝ _ qq65 qq161 qq141 RankCircuits.Cash.Proof.z qq65 qq490 (@RankCircuits.Cash.Proof.azr ℝ qq2 qq65)
       have qq492 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq184 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
       have qq493 := @RankCircuits.Cash.Proof.both ℝ _ qq202 qq196 qq141 qq445 qq65 RankCircuits.Cash.Proof.z qq65 qq491 qq492 (@RankCircuits.Cash.Proof.azr ℝ qq2 qq65)
       have qq494 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 RankCircuits.Cash.Proof.eps (⟨999995, 0, 1⟩) (⟨3, 0, 1⟩) (⟨499999, 0, 0⟩) rfl
       have qq495 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq42 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
       let qq496 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq42
       have qq497 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨499999, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq496
       have qq498 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq494 qq495 qq497
       let qq499 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨499999, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq496
       have qq500 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq498 qq493 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq499 qq65)
       have qq501 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have qq502 := @RankCircuits.Cash.Proof.right1 ℝ _ qq235 qq358 qq45 RankCircuits.Cash.Proof.z qq235 qq501 (@RankCircuits.Cash.Proof.azr ℝ qq2 qq235)
       have qq503 := @RankCircuits.Cash.Proof.right0 ℝ _ qq483 qq453 qq45 qq235 (RankCircuits.Cash.Proof.node qq235 qq453) qq502 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq235 qq453)
       have qq504 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq499 qq65) (RankCircuits.Cash.Proof.node qq235 qq453)
       have qq505 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq500 qq503 qq504
       have qq506 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq117 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
       have qq507 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq506 (@RankCircuits.Cash.Proof.azr ℝ qq2 qq363)
       have qq508 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq176 (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) rfl
       let qq509 := RankCircuits.Cash.Proof.leaf ⟨3, 0, 1⟩ qq176
       have qq510 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq508 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq146 qq509)
       let qq511 := RankCircuits.Cash.Proof.node qq146 qq509
       have qq512 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq510 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq511 qq390)
       let qq513 := RankCircuits.Cash.Proof.node qq511 qq390
       let qq514 := RankCircuits.Cash.Proof.node qq82 qq35
       have qq515 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq512 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq35 qq82) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq513 qq514)
       have qq516 := @RankCircuits.Cash.Proof.aj ℝ qq2 qq363 (RankCircuits.Cash.Proof.node qq513 qq514)
       have qq517 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq507 qq515 qq516
       have qq518 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq505 qq517 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have qq519 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq223 qq489 qq518
       have qq520 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq174 rfl
       let qq521 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq176
       have qq522 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq39 qq520 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq43 qq521)
       have qq523 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq360 rfl
       have qq524 := @RankCircuits.Cash.Proof.mulR ℝ _ qq52 qq82 qq82 qq521 qq257 (RankCircuits.Cash.Proof.node qq257 qq521) qq523 qq256 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq521 qq257)
       have qq525 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq176 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
       have qq526 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq43 qq257) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq176)
       have qq527 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq2 qq43 qq257) qq525 qq526
       have qq528 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq522 qq524 qq527
       have qq529 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq176) rfl
       have qq530 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq53) rfl
       have qq531 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq62 qq530 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq64 qq453)
       have qq532 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq64 qq453) qq521
       have qq533 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq531 qq529 qq532
       have qq534 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.hsq _ _ qq528) qq60 qq533
       have qq535 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 500000, 0⟩) (⟨0, 500000, 0⟩) qq15 rfl
       have qq536 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 500000, 0⟩) (⟨500000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq280) rfl
       have qq537 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq535 qq536 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have qq538 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left qq290 qq294) qq537
       have qq539 := @RankCircuits.Cash.Proof.ajs ℝ qq2 qq64 (RankCircuits.Cash.Proof.leaf ⟨0, 500000, 0⟩ RankCircuits.Cash.Proof.eps)
       let qq540 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 500000, 0⟩ RankCircuits.Cash.Proof.eps) qq64
       have qq541 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq539 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq540 qq453)
       let qq542 := RankCircuits.Cash.Proof.leaf ⟨500000, 0, 0⟩ qq280
       have qq543 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq540 qq453) (RankCircuits.Cash.Proof.node qq542 qq521)
       have qq544 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq541 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq521 qq542) qq543
       have qq545 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq534 qq538 qq544
       have qq546 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq7) rfl
       have qq547 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq53) rfl
       let qq548 := RankCircuits.Cash.Proof.node qq52 qq54
       have qq549 := @RankCircuits.Cash.Proof.mulR ℝ _ qq78 qq257 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq52 qq54 qq548 qq546 qq547 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq52 qq54)
       have qq550 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq360 rfl
       have qq551 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB P _ _ _ 1 2 qq15) rfl
       let qq552 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre P 3 RankCircuits.Cash.Proof.eps)
       have qq553 := @RankCircuits.Cash.Proof.mulR ℝ _ qq78 qq257 qq99 qq521 qq552 (RankCircuits.Cash.Proof.node qq552 qq521) qq550 qq551 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq521 qq552)
       have qq554 := @RankCircuits.Cash.Proof.aj ℝ qq2 qq548 (RankCircuits.Cash.Proof.node qq552 qq521)
       have qq555 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq549 qq553 qq554
       have qq556 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq422 qq354 qq555
       have qq557 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq122 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq558 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 t) qq557
       have qq559 := @RankCircuits.Cash.Proof.aj ℝ qq2 qq99 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq122)
       have qq560 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 P) qq558 qq559
       have qq561 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq560 ht'
       have qq562 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq111 qq561 qq179
       have qq563 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq562 qq60 qq195
       have qq564 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq176 (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
       let qq565 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq176
       have qq566 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq564 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq193 qq565)
       let qq567 := RankCircuits.Cash.Proof.node qq193 qq565
       have qq568 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq566 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq552 qq567)
       have qq569 := @RankCircuits.Cash.Proof.aj ℝ qq2 qq548 (RankCircuits.Cash.Proof.node qq552 qq567)
       have qq570 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq568 qq569
       have qq571 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq556 qq563 qq570
       have qq572 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 P)
       have qq573 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq572 qq427
       have qq574 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB P _ _ _ 2 2 qq15) rfl
       have qq575 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ qq573) qq574
       have qq576 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq577 := RankCircuits.Cash.Proof.normNeg _ _ _ qq575 qq576
       have qq578 := Eq.trans (RankCircuits.Cash.Rules.realNCeil qq375) (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castIntToNat ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _))
       let qq579 := max qq376 0
       let qq580 := RankCircuits.Cash.Proof.pre qq579 1 RankCircuits.Cash.Proof.eps
       have qq581 := @RankCircuits.Cash.Proof.ajs ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq580) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq50)
       have qq582 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq578 qq577 qq581
       have qq584 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq50) rfl
       have qq585 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq580) (@Eq.refl Bool true)
       let qq586 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq580
       have qq587 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq50) qq586
       have qq588 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq584 qq585 qq587
       let qq591 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq50) qq52
       have qq592 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq53 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
       let qq593 := RankCircuits.Cash.Proof.node qq586 qq446
       have qq594 := @RankCircuits.Cash.Proof.right1 ℝ _ qq586 qq54 qq453 qq446 qq593 qq592 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq586 qq446)
       let qq595 := RankCircuits.Cash.Proof.node qq540 qq591
       have qq596 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq2 qq540 qq591) qq594 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq595 qq593)
       have qq597 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq176 (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨0, 3, 1⟩) rfl
       let qq598 := RankCircuits.Cash.Proof.leaf ⟨0, 3, 1⟩ qq176
       have qq599 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq597 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq193 qq598)
       let qq600 := RankCircuits.Cash.Proof.node qq542 qq552
       let qq601 := RankCircuits.Cash.Proof.node qq193 qq598
       have qq602 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq2 qq542 qq552) qq599 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq600 qq601)
       have qq603 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq595 qq593) (RankCircuits.Cash.Proof.node qq600 qq601)
       have qq604 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq596 qq602 qq603
       have qq607 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq580 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let qq608 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq580
       have qq609 := @RankCircuits.Cash.Proof.normNeg ℝ _ qq579 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq580) qq608 (@RankCircuits.Cash.Proof.normAtom ℝ qq2 qq579) qq607
       have qq610 := @RankCircuits.Cash.Proof.ajs ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq377) qq608
       have qq611 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 qq376) qq609 qq610
       have qq613 := fun (qq606 : qq579 = qq376) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq611 qq606
       have qq615 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq609 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq608)
       have qq617 := fun (qq614 : qq579 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq615 qq614
       have qq618 := And.right (@RankCircuits.Cash.Rules.max_rule ℝ qq2 qq376 0)
       have qq620 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
       have qq621 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq8 qq620
       have qq622 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq621 qq259
       have qq623 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq257) qq94
       have qq624 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq622 qq623
       have qq625 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ qq257 qq78 _ qq573 qq9 (@RankCircuits.Cash.Proof.ajs ℝ _ qq257 qq78)) vv
       have qq626 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq96 qq625 qq624
       have qq627 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq626 qq110 (@RankCircuits.Cash.Proof.both ℝ _ _ qq94 _ _ qq257 _ qq257
         (@RankCircuits.Cash.Proof.left0 ℝ _ _ qq257 _ _ qq257 qq97 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq257)) (@RankCircuits.Cash.Proof.both ℝ _ qq82 qq88 qq99 _ _ _ _ qq343 (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq25 _ _
         (@Eq.refl Bool true)) qq103) (@RankCircuits.Cash.Proof.azr ℝ _ qq257))
       have qq628 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq627 qq627 qq574
       have qq630 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq580 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have qq634 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq580) rfl
       have qq635 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq377) rfl
       let qq636 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq377
       have qq637 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq580) qq636
       have qq638 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq634 qq635 qq637
       have qq639 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨499997500000, 0, 0⟩) (⟨499997500000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq25) rfl
       have qq640 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq107 qq32 qq639
       have qq641 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq224) rfl
       have qq642 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 1⟩) (⟨0, 500000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq280) rfl
       have qq643 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq641 qq642 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have qq644 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq330 qq60 qq643
       let qq645 := RankCircuits.Cash.Proof.leaf ⟨0, 500000, 0⟩ qq280
       let qq646 := RankCircuits.Cash.Proof.leaf ⟨499997500000, 0, 0⟩ qq25
       let qq647 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq224
       have qq648 := @RankCircuits.Cash.Proof.aj ℝ qq2 qq647 (RankCircuits.Cash.Proof.node qq645 qq646)
       have qq649 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq2 qq645 qq646) qq648
       have qq650 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq644 qq640 qq649
       have qq652 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq580 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
       have qq653 := @RankCircuits.Cash.Proof.left0 ℝ _ qq586 qq446 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq580) RankCircuits.Cash.Proof.z qq446 qq652 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq446)
       have qq654 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq653 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq647 qq446)
       let qq655 := RankCircuits.Cash.Proof.node qq647 qq446
       have qq656 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq654 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq595 qq655)
       have qq657 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq280 (⟨500000, 0, 0⟩) (⟨0, 500000, 0⟩) rfl
       have qq658 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq657 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq552)
       let qq659 := RankCircuits.Cash.Proof.node qq601 qq636
       have qq660 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq2 qq601 qq636) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq659 qq646)
       let qq661 := RankCircuits.Cash.Proof.node qq659 qq646
       have qq662 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq658 qq660 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq552 qq661)
       have qq663 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq595 qq655) (RankCircuits.Cash.Proof.node qq552 qq661)
       have qq664 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq656 qq662 qq663
       have qq666 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq224 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
       have qq667 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq53 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
       have qq668 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq666 qq667 qq103
       have qq669 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 RankCircuits.Cash.Proof.eps (⟨499999, 0, 0⟩) (⟨0, 500000, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq670 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq42 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
       have qq671 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨499999, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq496 (RankCircuits.Cash.Proof.leaf ⟨0, 500000, 0⟩ RankCircuits.Cash.Proof.eps) qq64
         (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq669 qq670 qq416
       have qq672 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq50 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
       have qq673 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq50) qq52 qq65 RankCircuits.Cash.Proof.z qq52 qq672 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq52)
       have qq674 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq52
       have qq675 := @RankCircuits.Cash.Proof.both ℝ _ qq499 qq65 qq540 qq591 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq52 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
         ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq52) qq671 qq673 qq674
       have qq676 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq52)
       have qq677 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq675 qq668 qq676
       have qq678 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 (RankCircuits.Cash.Proof.pre P 3 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have qq679 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq176 (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) rfl
       have qq680 := @RankCircuits.Cash.Proof.both ℝ _ qq146 qq509 qq193 qq598 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq208 qq679 qq103
       have qq681 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq377 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
       have qq682 := @RankCircuits.Cash.Proof.both ℝ _ qq511 qq390 qq601 qq636 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq680 qq681 qq103
       have qq683 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq25 (⟨0, 499997500000, 0⟩) (⟨499997500000, 0, 0⟩) rfl
       have qq684 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq683 (@RankCircuits.Cash.Proof.azr ℝ qq2 qq82)
       have qq685 := @RankCircuits.Cash.Proof.both ℝ _ qq513 qq514 qq659 qq646 RankCircuits.Cash.Proof.z qq82 qq82 qq682 qq684 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq82)
       have qq686 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq678 qq685 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq82)
       have qq687 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq677 qq686 (@RankCircuits.Cash.Proof.aj ℝ _ _ qq82)
       have qq690 := fun (qq1 : (¬Nat.cast U ≤ (P ^ 2) ^ 2 :)) => have qq583 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq582 (RankCircuits.Cash.Proof.negLE _ _ _ qq1) :);
         have qq589 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq583 qq60 qq588 :); have qq590 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq571 qq589
         (@RankCircuits.Cash.Proof.left0 ℝ _ qq548 _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ qq52 qq54 _ qq586 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ qq52 _) (@RankCircuits.Cash.Proof.ajs ℝ _ qq54 qq586)
         (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have qq605 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq545 qq590 qq604 :);
         have qq629 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq628 qq583 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ qq51 _ _ qq576 (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); have qq632 := (fun
         (qq619 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq qq608) => have qq631 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq619 qq629 qq630 :); (RankCircuits.Cash.Proof.hfalse qq631 :) :);
         have qq633 := (Or.resolve_right (Or.imp qq613 qq617 (And.right qq618)) qq632 :); have qq651 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ qq633 qq638) qq650
         (@RankCircuits.Cash.Proof.both ℝ _ _ qq636 qq647 _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ qq647) (@RankCircuits.Cash.Proof.right1 ℝ _ qq645 qq646 qq636 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ qq636 qq646)
         (@RankCircuits.Cash.Proof.aj ℝ _ qq645 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have qq665 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq605 qq651 qq664 :);
         have qq688 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq519 qq665 qq687 :); have qq689 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq11 qq688
         (@RankCircuits.Cash.Proof.both ℝ _ _ qq99 _ qq82 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ qq78 _ qq52 _ _ _ qq97 qq112 qq103) qq80 qq103) :); (RankCircuits.Cash.Proof.hfalse qq689 :)
       exact Classical.byContradiction qq690)
    gcongr
  · have u : (1-q)*U ≤ (1+t)*V := by (set_option backward.isDefEq.respectTransparency false in
                                      let qq2 := (1 + t) * Nat.cast V
                                      let qq3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                      have qq4 := @RankCircuits.Cash.Proof.azl ℝ qq3 RankCircuits.Cash.Proof.z
                                      have qq5 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq3) qq4
                                      let qq6 := RankCircuits.Cash.Proof.pre q 1 RankCircuits.Cash.Proof.eps
                                      have qq7 := @RankCircuits.Cash.Proof.azr ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq6)
                                      have qq8 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 q) qq5 qq7
                                      have qq9 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq8 hq
                                      let qq10 := RankCircuits.Cash.Proof.pre P 1 RankCircuits.Cash.Proof.eps
                                      have qq11 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have qq12 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 P) qq11
                                      have qq13 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.realNCeil P) (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castIntToNat ℝ _ _)
                                        (@RankCircuits.Cash.Proof.normAtom ℝ _ _))) qq12 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have qq14 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq13 (And.left hv)
                                      have qq15 := RankCircuits.Cash.Proof.preL q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq10)
                                      have qq16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq15 rfl
                                      let qq17 : ℝ := max (Int.cast ⌈P⌉) 0
                                      have qq18 := RankCircuits.Cash.Proof.preR qq17 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq6)
                                      have qq19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq18 rfl
                                      let qq20 := RankCircuits.Cash.Proof.pre qq17 1 qq6
                                      let qq21 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq20
                                      have qq22 := @RankCircuits.Cash.Proof.aj ℝ qq3 qq21 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q 1 qq10))
                                      have qq23 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq19 qq16 qq22
                                      have qq24 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq9 qq14 qq23
                                      let qq25 := RankCircuits.Cash.Proof.pre qq17 1 RankCircuits.Cash.Proof.eps
                                      have qq26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq25) (@Eq.refl Bool true)
                                      have qq27 := RankCircuits.Cash.Proof.preL t _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq25)
                                      have qq28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq27 rfl
                                      let qq29 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq25
                                      let qq30 := RankCircuits.Cash.Proof.pre t 1 qq25
                                      let qq31 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq30
                                      have qq32 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq26 qq28 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq29 qq31)
                                      have qq33 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ t _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ t)
                                        (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.realNCeil P) (@Eq.trans ℝ _ qq17 _ (@RankCircuits.Cash.Rules.castIntToNat ℝ _ _)
                                        (@RankCircuits.Cash.Proof.normAtom ℝ _ qq17))) qq32
                                      have qq34 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have qq35 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      let qq36 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq25
                                      let qq37 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq30
                                      have qq38 := @RankCircuits.Cash.Proof.both ℝ _ qq29 qq31 qq36 qq37 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq34 qq35 qq4
                                      have qq39 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.realNCeil qq2) (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castIntToNat ℝ _ _)
                                        (@RankCircuits.Cash.Proof.normAtom ℝ _ _))) (RankCircuits.Cash.Proof.normNeg _ _ _ qq33 qq38) (@RankCircuits.Cash.Proof.right1 ℝ _ qq36 qq37 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ qq37)
                                        (@RankCircuits.Cash.Proof.aj ℝ _ qq36 _))
                                      have qq40 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq39 (And.left hu)
                                      have qq41 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                      have qq42 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
                                      have qq43 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq3 10)
                                      have qq44 := @RankCircuits.Cash.Proof.epsL ℝ qq3 RankCircuits.Cash.Proof.eps
                                      have qq45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) qq44 rfl
                                      have qq46 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq43 qq45
                                      have qq47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) qq44 rfl
                                      have qq48 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq46 (@RankCircuits.Cash.Proof.normNat ℝ qq3 10) qq47
                                      have qq49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) qq44 rfl
                                      have qq50 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq48 qq49
                                      have qq51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) qq44 rfl
                                      have qq52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) qq44 rfl
                                      have qq53 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) (RankCircuits.Cash.Proof.invConst _ _ _ qq50 qq51) qq52
                                      have qq54 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have qq55 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 q) qq54
                                      let qq56 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq6
                                      have qq57 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) qq56
                                      have qq58 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans qq42 qq53) qq55 qq57
                                      have qq59 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq58 hq'
                                      have qq60 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨1000000, 0, 0⟩) rfl
                                      have qq61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) qq44 rfl
                                      have qq62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq6) rfl
                                      have qq63 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq6)
                                      have qq64 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq61 qq62 qq63
                                      have qq65 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq59 qq60 qq64
                                      have qq66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq6) rfl
                                      have qq67 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq9 qq60 qq66
                                      have qq68 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq6 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                      have qq69 := @RankCircuits.Cash.Proof.azr ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                      have qq70 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq68 qq69
                                      have qq71 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq65 qq67 qq70
                                      have qq72 := @RankCircuits.Cash.Proof.azr ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre t 1 RankCircuits.Cash.Proof.eps))
                                      have qq73 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 t) qq5 qq72
                                      have qq74 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq73 ht
                                      have qq75 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                        (RankCircuits.Cash.Proof.pre t 1 RankCircuits.Cash.Proof.eps))
                                      have qq76 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq71 qq74 qq75
                                      have qq77 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 (RankCircuits.Cash.Proof.pre t 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have qq78 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 t) qq77
                                      let qq79 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq10
                                      have qq80 := @RankCircuits.Cash.Proof.ajs ℝ qq3 qq79 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre t 1 RankCircuits.Cash.Proof.eps))
                                      have qq81 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 P) qq78 qq80
                                      have qq82 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq81 ht'
                                      have qq83 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq77 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq79)
                                      have qq84 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq74 qq82 qq83
                                      have qq85 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have qq86 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq85 (@RankCircuits.Cash.Proof.azr ℝ qq3 qq29)
                                      have qq87 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq14 qq84 qq86
                                      have qq88 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq76 qq87 qq32
                                      have qq89 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq40 qq88 (@RankCircuits.Cash.Proof.both ℝ _ qq36 _ qq29 qq31 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq25 _ _
                                        (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.left0 ℝ _ qq37 _ qq31 _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq30 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _))
                                        (@RankCircuits.Cash.Proof.azl ℝ _ _))
                                      let qq90 : ℝ := Int.cast ⌈qq2⌉
                                      let qq91 := max qq90 0
                                      let qq92 := RankCircuits.Cash.Proof.pre qq91 1 RankCircuits.Cash.Proof.eps
                                      have qq93 := RankCircuits.Cash.Proof.preL q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq92)
                                      have qq94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq93 (@Eq.refl Bool true)
                                      have qq95 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq9 qq89 qq94
                                      have qq96 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq56
                                      have qq97 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) qq55 qq96
                                      have qq98 := Eq.trans (RankCircuits.Cash.Rules.realNCeil qq2) (@Eq.trans ℝ _ qq91 _ (@RankCircuits.Cash.Rules.castIntToNat ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ qq91))
                                      have qq99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq92) rfl
                                      have qq100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq93 rfl
                                      let qq101 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq92
                                      let qq102 := RankCircuits.Cash.Proof.pre q 1 qq92
                                      let qq103 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq102
                                      have qq104 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq99 qq100 (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq101 qq103)
                                      have qq105 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq97 qq98 qq104
                                      have qq106 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq105 (RankCircuits.Cash.Proof.normNeg _ _ _ qq33 qq38) (@RankCircuits.Cash.Proof.right1 ℝ _ qq36 qq37 _ _ _
                                        (@RankCircuits.Cash.Proof.ajs ℝ _ _ qq37) (@RankCircuits.Cash.Proof.aj ℝ _ qq36 _))
                                      have qq108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq102) (@Eq.refl Bool true)
                                      have qq109 := @RankCircuits.Cash.Proof.mulR ℝ _ qq103 qq101 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq103 qq101 (RankCircuits.Cash.Proof.node qq103 qq101) qq108 qq99
                                        (@RankCircuits.Cash.Proof.aj ℝ qq3 qq103 qq101)
                                      have qq110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) qq93 rfl
                                      have qq111 := RankCircuits.Cash.Proof.preB q _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq92)
                                      have qq112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) qq111 rfl
                                      let qq113 := RankCircuits.Cash.Proof.pre q 2 qq92
                                      let qq114 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ qq113
                                      let qq115 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq102
                                      have qq116 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq112 qq110 (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq114 qq115)
                                      have qq117 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq102 (⟨0, 1, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1000001, 0⟩) rfl
                                      let qq118 := RankCircuits.Cash.Proof.leaf ⟨0, 1000001, 0⟩ qq102
                                      let qq119 := RankCircuits.Cash.Proof.node qq101 qq114
                                      have qq120 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq117 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq101 qq114) (@RankCircuits.Cash.Proof.aj ℝ qq3 qq118 qq119)
                                      have qq121 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq109 qq116 qq120
                                      have qq122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq30) (@Eq.refl Bool true)
                                      have qq123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (RankCircuits.Cash.Proof.preR t _ _ _ 1 qq18) rfl
                                      let qq124 := RankCircuits.Cash.Proof.pre t 1 qq20
                                      let qq125 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ qq124
                                      have qq126 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq122 qq123 (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq37 qq125)
                                      let qq127 := RankCircuits.Cash.Proof.node qq125 qq37
                                      let qq128 := RankCircuits.Cash.Proof.node qq118 qq119
                                      have qq129 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq126 qq121 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq127 qq128)
                                      have qq130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq25) rfl
                                      have qq131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) qq18 rfl
                                      let qq132 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ qq20
                                      have qq133 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq130 qq131 (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq36 qq132)
                                      let qq134 := RankCircuits.Cash.Proof.node qq132 qq36
                                      let qq135 := RankCircuits.Cash.Proof.node qq127 qq128
                                      have qq136 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq133 qq129 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq134 qq135)
                                      have qq138 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq102 (⟨1, 0, 0⟩) (⟨0, 1000001, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                      let qq139 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq102
                                      let qq140 := RankCircuits.Cash.Proof.node qq115 qq119
                                      have qq141 := @RankCircuits.Cash.Proof.right0 ℝ _ qq118 qq119 qq139 qq115 qq140 qq138 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq115 qq119)
                                      have qq142 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq141 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq127 qq140)
                                      have qq143 := @RankCircuits.Cash.Proof.aj ℝ qq3 qq134 (RankCircuits.Cash.Proof.node qq127 qq140)
                                      have qq144 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq142 qq143
                                      have qq146 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq74 qq87 qq28
                                      have qq147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq18 rfl
                                      have qq148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR t _ _ _ 1 qq18) rfl
                                      have qq149 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq111 rfl
                                      let qq150 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq113
                                      have qq151 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq149 qq94 (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq150 qq139)
                                      let qq152 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq124
                                      let qq153 := RankCircuits.Cash.Proof.node qq139 qq150
                                      have qq154 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq148 qq151 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq152 qq153)
                                      let qq155 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq20
                                      have qq156 := @RankCircuits.Cash.Proof.aj ℝ qq3 qq155 (RankCircuits.Cash.Proof.node qq152 qq153)
                                      have qq157 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq147 qq154 qq156
                                      have qq159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq20) (@Eq.refl Bool true)
                                      have qq160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq124) (@Eq.refl Bool true)
                                      have qq161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq102) (@Eq.refl Bool true)
                                      have qq162 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq113) (@Eq.refl Bool true)
                                      let qq163 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ qq102
                                      let qq164 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq113
                                      have qq165 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq161 qq162 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq163 qq164)
                                      let qq166 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq124
                                      let qq167 := RankCircuits.Cash.Proof.node qq163 qq164
                                      have qq168 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq160 qq165 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq166 qq167)
                                      let qq169 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq20
                                      have qq170 := @RankCircuits.Cash.Proof.aj ℝ qq3 qq169 (RankCircuits.Cash.Proof.node qq166 qq167)
                                      have qq171 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq159 qq168 qq170
                                      have qq174 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq20 (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                      have qq175 := @RankCircuits.Cash.Proof.left0 ℝ _ qq132 qq36 qq169 RankCircuits.Cash.Proof.z qq36 qq174 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq36)
                                      have qq176 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq124 (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                      have qq177 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have qq178 := @RankCircuits.Cash.Proof.both ℝ _ qq125 qq37 qq166 qq31 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq176 qq177 qq4
                                      have qq179 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq102 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                      have qq180 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq113 (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                      have qq181 := @RankCircuits.Cash.Proof.left1 ℝ _ qq101 qq114 qq164 RankCircuits.Cash.Proof.z qq101 qq180 (@RankCircuits.Cash.Proof.azr ℝ qq3 qq101)
                                      have qq182 := @RankCircuits.Cash.Proof.both ℝ _ qq115 qq119 qq163 qq164 RankCircuits.Cash.Proof.z qq101 qq101 qq179 qq181 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq101)
                                      let qq183 := RankCircuits.Cash.Proof.node qq166 qq31
                                      have qq184 := @RankCircuits.Cash.Proof.both ℝ _ qq127 qq140 qq183 qq167 RankCircuits.Cash.Proof.z qq101 qq101 qq178 qq182 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq101)
                                      have qq185 := @RankCircuits.Cash.Proof.both ℝ _ qq134 (RankCircuits.Cash.Proof.node qq127 qq140) qq169 (RankCircuits.Cash.Proof.node qq183 qq167) qq36 qq101
                                        (RankCircuits.Cash.Proof.node qq36 qq101) qq175 qq184 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq36 qq101)
                                      let qq188 := RankCircuits.Cash.Proof.pre q⁻¹ 1 RankCircuits.Cash.Proof.eps
                                      have qq189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq188) rfl
                                      have qq190 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) (@RankCircuits.Cash.Proof.normAtom ℝ qq3 (q⁻¹)) qq189
                                      have qq191 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq3 1 q) qq190
                                      have qq192 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq188 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have qq193 := RankCircuits.Cash.Proof.normNeg _ _ _ qq191 qq192
                                      have qq194 := @RankCircuits.Cash.Proof.ajs ℝ qq3 qq79 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq188)
                                      have qq195 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 P) qq193 qq194
                                      have qq196 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq195 hP
                                      have qq197 := RankCircuits.Cash.Proof.preL q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq188)
                                      have qq198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq197 rfl
                                      have qq199 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq15 rfl
                                      have qq200 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq198 qq199 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have qq201 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq9 qq196 qq200
                                      have qq203 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq3) qq55 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq56)
                                      have qq205 := fun (qq202 : q = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq203 qq202
                                      let qq207 := RankCircuits.Cash.Proof.pre q 1 qq188
                                      have qq208 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq207 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have qq209 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq197 rfl
                                      have qq210 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 q) (@RankCircuits.Cash.Proof.normAtom ℝ qq3 (q⁻¹)) qq209
                                      have qq211 := RankCircuits.Cash.Proof.normNeg _ _ _ qq210 qq208
                                      have qq212 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq207)
                                      have qq213 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) qq211 qq212
                                      have qq215 := fun (qq206 : q * q⁻¹ = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq213 qq206
                                      have qq216 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ qq3 q)
                                      have qq217 := Or.imp qq205 qq215 (And.right (And.right (And.right qq216)))
                                      have qq219 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have qq221 := fun (qq218 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq qq56) => have qq220 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq218 qq9 qq219 :);
                                        (RankCircuits.Cash.Proof.hfalse qq220 :)
                                      have qq222 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq44 rfl
                                      have qq223 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq207) rfl
                                      have qq224 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq222 qq223 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have qq225 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left qq217 qq221) qq224
                                      let qq226 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq207
                                      let qq227 := RankCircuits.Cash.Proof.node qq36 qq226
                                      have qq228 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq226 qq36) (@RankCircuits.Cash.Proof.aj ℝ qq3 qq132 qq227)
                                      let qq229 := RankCircuits.Cash.Proof.node qq132 qq227
                                      have qq230 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq229
                                      have qq231 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq228 qq230
                                      have qq232 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq229) qq135
                                      have qq233 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq231 qq232
                                      have qq235 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq134
                                      have qq236 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq207 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have qq237 := @RankCircuits.Cash.Proof.right1 ℝ _ qq36 qq226 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq207) RankCircuits.Cash.Proof.z qq36 qq236 (@RankCircuits.Cash.Proof.azr ℝ qq3 qq36)
                                      have qq238 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq237 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq132 qq36)
                                      have qq239 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq238 qq235
                                      let qq240 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q 1 qq10)
                                      let qq241 := RankCircuits.Cash.Proof.node qq118 qq240
                                      have qq242 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq240 qq118) (@RankCircuits.Cash.Proof.aj ℝ qq3 qq241 qq119)
                                      let qq243 := RankCircuits.Cash.Proof.node qq241 qq119
                                      have qq244 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq242 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq127 qq243)
                                      have qq245 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq134) (RankCircuits.Cash.Proof.node qq127 qq243)
                                      have qq246 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq239 qq244 qq245
                                      let qq248 := RankCircuits.Cash.Proof.node qq115 qq240
                                      have qq249 := @RankCircuits.Cash.Proof.right0 ℝ _ qq118 qq240 qq139 qq115 qq248 qq138 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq115 qq240)
                                      have qq250 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq249 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq248 qq119)
                                      let qq251 := RankCircuits.Cash.Proof.node qq248 qq119
                                      have qq252 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq250 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq127 qq251)
                                      have qq253 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq20 (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨999999, 0, 0⟩) rfl
                                      let qq254 := RankCircuits.Cash.Proof.leaf ⟨999999, 0, 0⟩ qq20
                                      have qq255 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq253 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq254 qq36)
                                      let qq256 := RankCircuits.Cash.Proof.node qq254 qq36
                                      have qq257 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq256
                                      have qq258 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq255 qq257
                                      have qq259 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq256) (RankCircuits.Cash.Proof.node qq127 qq251)
                                      have qq260 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq258 qq252 qq259
                                      have qq262 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ qq33 (@RankCircuits.Cash.Proof.normOne ℝ qq3) (@RankCircuits.Cash.Proof.left0 ℝ _ qq29 qq31 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ qq29 _)
                                        (@RankCircuits.Cash.Proof.aj ℝ _ _ qq31))
                                      let qq263 := RankCircuits.Cash.Proof.pre qq90 1 RankCircuits.Cash.Proof.eps
                                      have qq264 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq263 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have qq265 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 qq90) qq264
                                      let qq266 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq263
                                      let qq267 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq29
                                      have qq268 := @RankCircuits.Cash.Proof.aj ℝ qq3 qq267 (RankCircuits.Cash.Proof.node qq266 qq31)
                                      have qq269 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq31 qq266) qq268
                                      have qq270 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq262 qq265 qq269
                                      have qq271 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq270 (And.right (RankCircuits.Cash.Rules.realCeil qq2))
                                      have qq273 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq92 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      let qq274 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq92
                                      have qq275 := @RankCircuits.Cash.Proof.normNeg ℝ _ qq91 qq101 qq274 (@RankCircuits.Cash.Proof.normAtom ℝ qq3 qq91) qq273
                                      have qq276 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq263) qq274
                                      have qq277 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 qq90) qq275 qq276
                                      have qq279 := fun (qq272 : qq91 = qq90) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq277 qq272
                                      have qq281 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq3) qq275 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq274)
                                      have qq283 := fun (qq280 : qq91 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq281 qq280
                                      have qq284 := And.right (@RankCircuits.Cash.Rules.max_rule ℝ qq3 qq90 0)
                                      have qq286 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq92 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have qq288 := fun (qq285 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq qq274) =>
                                        have qq287 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq285 qq89 qq286 :); (RankCircuits.Cash.Proof.hfalse qq287 :)
                                      have qq289 := Or.resolve_right (Or.imp qq279 qq283 (And.right qq284)) qq288
                                      have qq290 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq263 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have qq291 := @RankCircuits.Cash.Proof.left0 ℝ _ qq266 qq31 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq263) RankCircuits.Cash.Proof.z qq31 qq290 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq31)
                                      have qq292 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq291 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq31 qq274)
                                      have qq293 := @RankCircuits.Cash.Proof.aj ℝ qq3 qq267 (RankCircuits.Cash.Proof.node qq31 qq274)
                                      have qq294 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq292 qq293
                                      have qq295 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq271 qq289 qq294
                                      have qq296 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq44 rfl
                                      have qq297 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq6) rfl
                                      have qq298 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq296 qq297 qq63
                                      have qq299 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) qq18 rfl
                                      let qq300 := RankCircuits.Cash.Proof.node qq169 qq29
                                      have qq301 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq6) qq29 qq29 qq169 qq300 qq26 qq299
                                        (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq29 qq169)
                                      let qq302 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq6)
                                      have qq303 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq298 qq301 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq302 qq300)
                                      have qq304 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq30) rfl
                                      have qq305 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (RankCircuits.Cash.Proof.preR t _ _ _ 1 qq18) rfl
                                      have qq306 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq6) qq31 qq31 qq166 qq183 qq304 qq305
                                        (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq31 qq166)
                                      have qq307 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq92) rfl
                                      have qq308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) qq93 rfl
                                      let qq309 := RankCircuits.Cash.Proof.node qq163 qq274
                                      have qq310 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                        ⟨0, 1000000, 0⟩ qq6) qq274 qq274 qq163 qq309 qq307 qq308 (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq274 qq163)
                                      have qq311 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq306 qq310 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq183 qq309)
                                      have qq312 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node qq302 qq300) (RankCircuits.Cash.Proof.node qq183 qq309)
                                      have qq313 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq303 qq311 qq312
                                      have qq314 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq65 qq295 qq313
                                      have qq315 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq6) rfl
                                      have qq316 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq6) qq21
                                      have qq317 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq315 qq19 qq316
                                      have qq318 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR t _ _ _ 1 qq18) rfl
                                      have qq319 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq93 rfl
                                      let qq320 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq124
                                      have qq321 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq318 qq319 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq320 qq103)
                                      have qq322 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq6) qq21) (RankCircuits.Cash.Proof.node qq320 qq103)
                                      have qq323 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq317 qq321 qq322
                                      have qq324 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq9 qq295 qq323
                                      have qq325 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq20) rfl
                                      have qq326 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ qq6) qq132
                                      have qq327 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq6) qq21 (RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                        ⟨1000000, 0, 0⟩ qq6) qq132 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ qq6) qq132) qq66 qq325 qq326
                                      have qq328 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq124) rfl
                                      have qq329 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq102) rfl
                                      have qq330 := @RankCircuits.Cash.Proof.mulL ℝ _ qq320 qq103 (RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq125 qq115 (RankCircuits.Cash.Proof.node qq125 qq115) qq328 qq329
                                        (@RankCircuits.Cash.Proof.aj ℝ qq3 qq125 qq115)
                                      have qq331 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ qq6) qq132) (RankCircuits.Cash.Proof.node qq125 qq115)
                                      have qq332 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq327 qq330 qq331
                                      have qq333 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq324 qq60 qq332
                                      have qq334 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq20 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                      have qq335 := @RankCircuits.Cash.Proof.left0 ℝ _ qq169 qq29 qq132 RankCircuits.Cash.Proof.z qq29 qq334 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq29)
                                      have qq336 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq29
                                      have qq337 := @RankCircuits.Cash.Proof.both ℝ _ qq302 qq300 (RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ qq6) qq132 (RankCircuits.Cash.Proof.leaf
                                        ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq29 qq267 qq70 qq335 qq336
                                      have qq338 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq124 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                      have qq339 := @RankCircuits.Cash.Proof.left0 ℝ _ qq166 qq31 qq125 RankCircuits.Cash.Proof.z qq31 qq338 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq31)
                                      have qq340 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq102 (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                      have qq341 := @RankCircuits.Cash.Proof.left0 ℝ _ qq163 qq274 qq115 RankCircuits.Cash.Proof.z qq274 qq340 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq274)
                                      have qq342 := @RankCircuits.Cash.Proof.both ℝ _ qq183 qq309 qq125 qq115 qq31 qq274 (RankCircuits.Cash.Proof.node qq31 qq274) qq339 qq341 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq31 qq274)
                                      have qq343 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq337 qq342 qq293
                                      have qq344 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq314 qq333 qq343
                                      have qq345 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq300
                                      have qq346 := @RankCircuits.Cash.Proof.left1 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq29 qq169 qq300 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                        ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq300) (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq29 qq169) qq345
                                      let qq347 := RankCircuits.Cash.Proof.node qq274 qq164
                                      have qq348 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq3 qq274 qq164) (@RankCircuits.Cash.Proof.aj ℝ qq3 qq163 qq347)
                                      let qq349 := RankCircuits.Cash.Proof.node qq163 qq347
                                      have qq350 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq31 qq166) qq348 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq183 qq349)
                                      have qq351 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq300) (RankCircuits.Cash.Proof.node qq183 qq349)
                                      have qq352 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq346 qq350 qq351
                                      have qq354 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have qq355 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq20 (⟨999999, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have qq356 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have qq357 := @RankCircuits.Cash.Proof.both ℝ _ qq254 qq36 qq169 qq29 qq155 RankCircuits.Cash.Proof.z qq155 qq355 qq356 (@RankCircuits.Cash.Proof.azr ℝ qq3 qq155)
                                      have qq358 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq256 (RankCircuits.Cash.Proof.leaf
                                        ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq300 RankCircuits.Cash.Proof.z qq155 qq155 qq354 qq357 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq155)
                                      have qq359 := @RankCircuits.Cash.Proof.left0 ℝ _ qq115 qq240 qq163 RankCircuits.Cash.Proof.z qq240 qq179 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq240)
                                      have qq360 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq273 qq180 qq4
                                      have qq361 := @RankCircuits.Cash.Proof.both ℝ _ qq248 qq119 qq163 qq347 qq240 RankCircuits.Cash.Proof.z qq240 qq359 qq360 (@RankCircuits.Cash.Proof.azr ℝ qq3 qq240)
                                      have qq362 := @RankCircuits.Cash.Proof.both ℝ _ qq127 qq251 qq183 qq349 RankCircuits.Cash.Proof.z qq240 qq240 qq178 qq361 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq240)
                                      have qq363 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq256) (RankCircuits.Cash.Proof.node qq127 qq251)
                                        (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq300) (RankCircuits.Cash.Proof.node qq183 qq349) qq155 qq240
                                        (RankCircuits.Cash.Proof.node qq155 qq240) qq358 qq362 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq155 qq240)
                                      have qq366 := fun (qq1 : ¬(1 - q) * Nat.cast U ≤ qq2) => have qq107 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq106 (RankCircuits.Cash.Proof.negLE _ _ _ qq1) :);
                                        have qq137 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq65 qq107 qq136 :);
                                        have qq145 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq95 qq137 qq144 :);
                                        have qq158 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq9 qq107 qq157 :); have qq172 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq158 qq60 qq171 :);
                                        have qq173 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq146 qq172 (@RankCircuits.Cash.Proof.right1 ℝ _ qq169 _ qq31 _ _
                                        (@RankCircuits.Cash.Proof.right0 ℝ _ qq166 qq167 qq31 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ qq31 qq166) (@RankCircuits.Cash.Proof.aj ℝ _ _ qq167)) (@RankCircuits.Cash.Proof.aj ℝ _ qq169 _)) :);
                                        have qq186 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq145 qq173 qq185 :);
                                        have qq187 := (RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq9 qq186 (@RankCircuits.Cash.Proof.mulR ℝ _ qq36 qq101 _ qq155 qq139 _ qq147 qq94
                                        (@RankCircuits.Cash.Proof.aj ℝ _ qq155 qq139)) :); have qq234 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ qq225 qq137 qq233 :);
                                        have qq247 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq201 qq234 qq246 :);
                                        have qq261 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq187 qq247 qq260 :);
                                        have qq353 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq344 qq172 qq352 :);
                                        have qq364 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq261 qq353 qq363 :);
                                        have qq365 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq24 qq364 (@RankCircuits.Cash.Proof.both ℝ _ qq21 _ qq155 qq240 _ _ _
                                        (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq20 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) qq4) :); (RankCircuits.Cash.Proof.hfalse qq365 :)
                                      exact Classical.byContradiction qq366)
    have w : (1-q)*(U*V+(U:ℝ)) ≤ U*V := by (set_option backward.isDefEq.respectTransparency false in
                                            let qq2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                            let qq3 : ℝ := max (Int.cast ⌈P⌉) 0
                                            let qq4 := RankCircuits.Cash.Proof.pre qq3 1 RankCircuits.Cash.Proof.eps
                                            have qq5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq4) (@Eq.refl Bool true)
                                            have qq6 := @RankCircuits.Cash.Proof.epsR ℝ qq2 (RankCircuits.Cash.Proof.pre t 1 RankCircuits.Cash.Proof.eps)
                                            have qq7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR qq3 _ _ _ 1 qq6) rfl
                                            let qq8 := RankCircuits.Cash.Proof.pre qq3 1 (RankCircuits.Cash.Proof.pre t 1 RankCircuits.Cash.Proof.eps)
                                            have qq9 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq4) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq8)
                                            have qq10 := @RankCircuits.Cash.Proof.mulL _ qq2 _ _ _ _ _ _ qq5 qq7 qq9
                                            have qq11 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ t _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ t)
                                              (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.realNCeil P) (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castIntToNat ℝ _ _)
                                              (@RankCircuits.Cash.Proof.normAtom ℝ _ _))) qq10
                                            let qq12 : ℝ := max (Int.cast ⌈(1 + t) * Nat.cast V⌉) 0
                                            let qq13 := RankCircuits.Cash.Proof.pre qq12 1 RankCircuits.Cash.Proof.eps
                                            have qq14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq13) (@Eq.refl Bool true)
                                            let qq15 := RankCircuits.Cash.Proof.pre q 1 RankCircuits.Cash.Proof.eps
                                            have qq16 := RankCircuits.Cash.Proof.preR qq12 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq15)
                                            have qq17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq16 (@Eq.refl Bool true)
                                            let qq18 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq13
                                            let qq19 := RankCircuits.Cash.Proof.pre qq12 1 qq15
                                            let qq20 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq19
                                            have qq21 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq14 qq17 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq18 qq20)
                                            have qq22 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have qq23 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 q) qq22
                                            let qq24 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq15
                                            have qq25 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq24
                                            have qq26 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) qq23 qq25
                                            have qq27 := RankCircuits.Cash.Rules.realNCeil ((1 + t) * Nat.cast V)
                                            have qq28 := Eq.trans qq27 (@Eq.trans ℝ _ qq12 qq18 (@RankCircuits.Cash.Rules.castIntToNat ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ qq12))
                                            have qq29 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq26 qq28 qq21
                                            have qq30 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have qq31 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have qq32 := @RankCircuits.Cash.Proof.azl ℝ qq2 RankCircuits.Cash.Proof.z
                                            have qq33 := @RankCircuits.Cash.Proof.both ℝ _ qq20 qq18 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq19) (RankCircuits.Cash.Proof.leaf
                                              ⟨0, 1, 0⟩ qq13) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq30 qq31 qq32
                                            have qq34 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq11 (RankCircuits.Cash.Proof.normNeg _ _ _ qq29 qq33) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                              (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                            have qq35 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq34 u
                                            let qq36 := RankCircuits.Cash.Proof.pre q⁻¹ 1 RankCircuits.Cash.Proof.eps
                                            have qq37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq36) rfl
                                            have qq38 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 (q⁻¹)) qq37
                                            have qq39 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq2 1 q) qq38
                                            have qq40 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            let qq41 := RankCircuits.Cash.Proof.pre P 1 RankCircuits.Cash.Proof.eps
                                            have qq42 := @RankCircuits.Cash.Proof.ajs ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq41) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq36)
                                            have qq43 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 P) (RankCircuits.Cash.Proof.normNeg _ _ _ qq39 qq40) qq42
                                            have qq44 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq43 hP
                                            have qq45 := RankCircuits.Cash.Proof.preR t _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq36)
                                            have qq46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR qq3 _ _ _ 1 qq45) rfl
                                            have qq47 := RankCircuits.Cash.Proof.preR q _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq36)
                                            have qq48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR qq12 _ _ _ 1 qq47) (@Eq.refl Bool true)
                                            have qq49 := RankCircuits.Cash.Proof.preR qq12 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq36)
                                            have qq50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq49 (@Eq.refl Bool true)
                                            let qq51 := RankCircuits.Cash.Proof.pre q 1 qq36
                                            let qq52 := RankCircuits.Cash.Proof.pre qq12 1 qq51
                                            let qq53 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq52
                                            let qq54 := RankCircuits.Cash.Proof.pre qq12 1 qq36
                                            let qq55 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq54
                                            have qq56 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq48 qq50 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq53 qq55)
                                            have qq57 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq46 qq56 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                            have qq58 := RankCircuits.Cash.Proof.preR qq3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq36)
                                            have qq59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq58 rfl
                                            let qq60 := RankCircuits.Cash.Proof.pre qq3 1 qq36
                                            let qq61 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq60
                                            let qq62 := RankCircuits.Cash.Proof.pre qq3 1 (RankCircuits.Cash.Proof.pre t 1 qq36)
                                            let qq63 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq62
                                            have qq64 := @RankCircuits.Cash.Proof.aj ℝ qq2 qq61 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node qq55 qq53) qq63)
                                            have qq65 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq59 qq57 qq64
                                            have qq66 := RankCircuits.Cash.Proof.preR t _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq41)
                                            have qq67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR qq3 _ _ _ 1 qq66) rfl
                                            have qq68 := RankCircuits.Cash.Proof.preR q _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq41)
                                            have qq69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR qq12 _ _ _ 1 qq68) (@Eq.refl Bool true)
                                            have qq70 := RankCircuits.Cash.Proof.preR qq12 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq41)
                                            have qq71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq70 (@Eq.refl Bool true)
                                            let qq72 := RankCircuits.Cash.Proof.pre qq12 1 (RankCircuits.Cash.Proof.pre q 1 qq41)
                                            let qq73 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq72
                                            let qq74 := RankCircuits.Cash.Proof.pre qq12 1 qq41
                                            let qq75 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq74
                                            have qq76 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq69 qq71 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq73 qq75)
                                            have qq77 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq67 qq76 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                            have qq78 := RankCircuits.Cash.Proof.preR qq3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq41)
                                            have qq79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq78 rfl
                                            let qq80 := RankCircuits.Cash.Proof.pre qq3 1 qq41
                                            let qq81 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq80
                                            let qq82 := RankCircuits.Cash.Proof.pre qq3 1 (RankCircuits.Cash.Proof.pre t 1 qq41)
                                            let qq83 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq82
                                            let qq84 := RankCircuits.Cash.Proof.node qq73 qq75
                                            have qq85 := @RankCircuits.Cash.Proof.ajs ℝ qq2 qq81 (RankCircuits.Cash.Proof.node qq83 qq84)
                                            have qq86 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq79 qq77 qq85
                                            let qq87 := RankCircuits.Cash.Proof.node qq61 qq83
                                            have qq88 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq2 qq61 qq83) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq87 qq84)
                                            let qq89 := RankCircuits.Cash.Proof.node qq53 qq81
                                            have qq90 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq2 qq53 qq81) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq55 qq89)
                                            let qq91 := RankCircuits.Cash.Proof.node qq55 qq89
                                            have qq92 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq90 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq91 qq63)
                                            have qq93 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq87 qq84) (RankCircuits.Cash.Proof.node qq91 qq63)
                                            have qq94 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq88 qq92 qq93
                                            have qq95 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq65 qq86 qq94
                                            have qq96 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq44 qq35 qq95
                                            have qq97 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have qq98 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            let qq99 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq4
                                            let qq100 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq8
                                            have qq101 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq4) (RankCircuits.Cash.Proof.leaf
                                              ⟨1, 0, 0⟩ qq8) qq99 qq100 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq97 qq98 qq32
                                            have qq102 := @RankCircuits.Cash.Proof.aj ℝ qq2 qq99 (RankCircuits.Cash.Proof.node qq100 qq18)
                                            have qq103 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq18 qq100) qq102
                                            have qq104 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq28 (RankCircuits.Cash.Proof.normNeg _ _ _ qq11 qq101) qq103
                                            have qq105 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq104 (And.left hu)
                                            let qq106 := RankCircuits.Cash.Proof.node qq81 qq100
                                            have qq107 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq2 qq81 qq100) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq53 qq106)
                                            let qq108 := RankCircuits.Cash.Proof.node qq53 qq106
                                            have qq109 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq107 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq55 qq108)
                                            let qq110 := RankCircuits.Cash.Proof.node qq55 qq108
                                            let qq111 := RankCircuits.Cash.Proof.node qq18 qq63
                                            have qq112 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq109 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq63 qq18) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq110 qq111)
                                            let qq113 := RankCircuits.Cash.Proof.node qq99 qq75
                                            have qq114 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq75 qq99) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq73 qq113)
                                            let qq115 := RankCircuits.Cash.Proof.node qq73 qq113
                                            have qq116 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq114 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq87 qq115)
                                            have qq117 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq87 qq115) (RankCircuits.Cash.Proof.node qq110 qq111)
                                            have qq118 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq116 qq112 qq117
                                            have qq119 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq96 qq105 qq118
                                            have qq120 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have qq121 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 P) qq120
                                            have qq122 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.realNCeil P) (@Eq.trans ℝ _ qq3 _ (@RankCircuits.Cash.Rules.castIntToNat ℝ _ _)
                                              (@RankCircuits.Cash.Proof.normAtom ℝ _ qq3))) qq121 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                            have qq123 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq122 (And.left hv)
                                            have qq124 := RankCircuits.Cash.Proof.preL qq3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq15)
                                            have qq125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR qq12 _ _ _ 1 qq124) (@Eq.refl Bool true)
                                            have qq126 := @RankCircuits.Cash.Proof.preR ℝ _ qq12 qq4 RankCircuits.Cash.Proof.eps qq4 1 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq4)
                                            have qq127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq126 (@Eq.refl Bool true)
                                            let qq128 := RankCircuits.Cash.Proof.pre qq12 1 (RankCircuits.Cash.Proof.pre qq3 1 qq15)
                                            let qq129 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq128
                                            let qq130 := RankCircuits.Cash.Proof.pre qq12 1 qq4
                                            let qq131 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq130
                                            have qq132 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq125 qq127 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq129 qq131)
                                            have qq133 := @RankCircuits.Cash.Proof.epsL ℝ qq2 (RankCircuits.Cash.Proof.pre t 1 RankCircuits.Cash.Proof.eps)
                                            have qq134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq3 _ _ _ 1 1 qq133) rfl
                                            let qq135 := RankCircuits.Cash.Proof.pre qq3 2 (RankCircuits.Cash.Proof.pre t 1 RankCircuits.Cash.Proof.eps)
                                            let qq136 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq135
                                            let qq137 := RankCircuits.Cash.Proof.node qq129 qq131
                                            have qq138 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq134 qq132 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq136 qq137)
                                            have qq139 := @RankCircuits.Cash.Proof.epsL ℝ qq2 RankCircuits.Cash.Proof.eps
                                            have qq140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq3 _ _ _ 1 1 qq139) rfl
                                            let qq141 := RankCircuits.Cash.Proof.pre qq3 2 RankCircuits.Cash.Proof.eps
                                            let qq142 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq141
                                            have qq143 := @RankCircuits.Cash.Proof.aj ℝ qq2 qq142 (RankCircuits.Cash.Proof.node qq137 qq136)
                                            have qq144 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq140 qq138 qq143
                                            have qq145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq78 rfl
                                            have qq146 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR qq3 _ _ _ 1 qq66) rfl
                                            have qq147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR qq12 _ _ _ 1 qq68) rfl
                                            have qq148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq70 rfl
                                            let qq149 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq72
                                            let qq150 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq74
                                            have qq151 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq147 qq148 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq149 qq150)
                                            let qq152 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq82
                                            let qq153 := RankCircuits.Cash.Proof.node qq149 qq150
                                            have qq154 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq146 qq151 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq152 qq153)
                                            let qq155 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq80
                                            have qq156 := @RankCircuits.Cash.Proof.ajs ℝ qq2 qq155 (RankCircuits.Cash.Proof.node qq152 qq153)
                                            have qq157 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq145 qq154 qq156
                                            let qq158 := RankCircuits.Cash.Proof.node qq152 qq142
                                            have qq159 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq142 qq152) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq158 qq153)
                                            let qq160 := RankCircuits.Cash.Proof.node qq155 qq131
                                            have qq161 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq131 qq155) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq129 qq160)
                                            let qq162 := RankCircuits.Cash.Proof.node qq129 qq160
                                            have qq163 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq161 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq162 qq136)
                                            have qq164 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq158 qq153) (RankCircuits.Cash.Proof.node qq162 qq136)
                                            have qq165 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq159 qq163 qq164
                                            have qq166 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq144 qq157 qq165
                                            have qq167 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq123 qq35 qq166
                                            have qq168 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have qq169 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq74 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have qq170 := @RankCircuits.Cash.Proof.left1 ℝ _ qq99 qq75 qq150 RankCircuits.Cash.Proof.z qq99 qq169 (@RankCircuits.Cash.Proof.azr ℝ qq2 qq99)
                                            have qq171 := @RankCircuits.Cash.Proof.both ℝ _ qq73 qq113 qq149 qq150 RankCircuits.Cash.Proof.z qq99 qq99 qq168 qq170 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq99)
                                            have qq172 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have qq173 := @RankCircuits.Cash.Proof.right0 ℝ _ qq152 qq142 qq83 RankCircuits.Cash.Proof.z qq142 qq172 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq142)
                                            have qq174 := @RankCircuits.Cash.Proof.left1 ℝ _ qq61 qq83 qq158 qq142 (RankCircuits.Cash.Proof.node qq61 qq142) qq173 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq61 qq142)
                                            have qq175 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq61 qq142) qq99
                                            have qq176 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq174 qq171 qq175
                                            have qq177 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have qq178 := @RankCircuits.Cash.Proof.left0 ℝ _ qq81 qq100 qq155 RankCircuits.Cash.Proof.z qq100 qq177 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq100)
                                            let qq179 := RankCircuits.Cash.Proof.node qq100 qq131
                                            have qq180 := @RankCircuits.Cash.Proof.right0 ℝ _ qq155 qq131 qq106 qq100 qq179 qq178 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq100 qq131)
                                            have qq181 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq180 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq53 qq179)
                                            let qq182 := RankCircuits.Cash.Proof.node qq129 qq55
                                            let qq183 := RankCircuits.Cash.Proof.node qq53 qq179
                                            have qq184 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq55 qq129) qq181 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq182 qq183)
                                            have qq185 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq182 qq183) (RankCircuits.Cash.Proof.node qq136 qq111)
                                            have qq186 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq184 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq111 qq136) qq185
                                            have qq187 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq176 qq186 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                            have qq188 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq119 qq167 qq187
                                            have qq190 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq23 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq24)
                                            have qq192 := fun (qq189 : q = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq190 qq189
                                            have qq194 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have qq195 := RankCircuits.Cash.Proof.preL q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq36)
                                            have qq196 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq195 rfl
                                            have qq197 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 q) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 (q⁻¹)) qq196
                                            have qq198 := RankCircuits.Cash.Proof.normNeg _ _ _ qq197 qq194
                                            have qq199 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) qq198 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                            have qq201 := fun (qq193 : q * q⁻¹ = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq199 qq193
                                            have qq202 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ qq2 q)
                                            have qq203 := Or.imp qq192 qq201 (And.right (And.right (And.right qq202)))
                                            have qq205 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq32
                                            have qq206 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq15)
                                            have qq207 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 q) qq205 qq206
                                            have qq208 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq207 hq
                                            have qq209 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have qq211 := fun (qq204 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq qq24) => have qq210 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq204 qq208 qq209 :);
                                              (RankCircuits.Cash.Proof.hfalse qq210 :)
                                            have qq212 := RankCircuits.Cash.Proof.preR qq12 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq51)
                                            have qq213 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq212 (@Eq.refl Bool true)
                                            have qq214 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq51) qq18 qq18 qq53
                                              (RankCircuits.Cash.Proof.node qq53 qq18) qq14 qq213 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq18 qq53)
                                            have qq215 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left qq203 qq211) qq214
                                            have qq216 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq52) (@Eq.refl Bool true)
                                            have qq217 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq13) (@Eq.refl Bool true)
                                            let qq218 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq52
                                            have qq219 := @RankCircuits.Cash.Proof.aj ℝ qq2 qq218 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq13)
                                            have qq220 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq216 qq217 qq219
                                            have qq221 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB qq3 _ _ _ 1 1 qq139) rfl
                                            have qq222 := RankCircuits.Cash.Proof.preL qq3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq41)
                                            have qq223 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq222 rfl
                                            let qq224 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq141
                                            have qq225 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq221 qq223 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq224 qq81)
                                            have qq226 := RankCircuits.Cash.Proof.preL t _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq41)
                                            have qq227 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL qq3 _ _ _ 1 qq226) rfl
                                            have qq228 := RankCircuits.Cash.Proof.preL qq12 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq41)
                                            have qq229 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq228 (@Eq.refl Bool true)
                                            have qq230 := @RankCircuits.Cash.Proof.mulL ℝ _ qq100 qq18 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq41) qq83 qq75 (RankCircuits.Cash.Proof.node qq83 qq75) qq227 qq229
                                              (@RankCircuits.Cash.Proof.aj ℝ qq2 qq83 qq75)
                                            have qq231 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB qq3 _ _ _ 1 1 qq6) rfl
                                            have qq232 := RankCircuits.Cash.Proof.preL qq12 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq4)
                                            have qq233 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq232 (@Eq.refl Bool true)
                                            let qq234 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq135
                                            let qq235 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq130
                                            have qq236 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq231 qq233 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq234 qq235)
                                            have qq237 := @RankCircuits.Cash.Proof.ajs ℝ qq2 (RankCircuits.Cash.Proof.node qq235 qq234) (RankCircuits.Cash.Proof.node qq83 qq75)
                                            have qq238 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq236 qq230 qq237
                                            have qq239 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq225 qq238 (@RankCircuits.Cash.Proof.both ℝ _ qq224 qq81 _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ qq83 qq75 qq224 _ _
                                              (@RankCircuits.Cash.Proof.ajs ℝ _ qq224 qq83) (@RankCircuits.Cash.Proof.aj ℝ _ _ qq75)) (@RankCircuits.Cash.Proof.right0 ℝ _ qq235 qq234 qq81 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ qq81 qq235)
                                              (@RankCircuits.Cash.Proof.aj ℝ _ _ qq234)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                            have qq240 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq105 qq123 qq239
                                            have qq241 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq58 rfl
                                            have qq242 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR qq3 _ _ _ 1 qq45) rfl
                                            have qq243 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq49 rfl
                                            let qq244 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq62
                                            let qq245 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq54
                                            have qq246 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq242 qq243 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq244 qq245)
                                            let qq247 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq60
                                            have qq248 := @RankCircuits.Cash.Proof.aj ℝ qq2 qq247 (RankCircuits.Cash.Proof.node qq245 qq244)
                                            have qq249 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq241 qq246 qq248
                                            have qq250 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq78 rfl
                                            have qq251 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR qq3 _ _ _ 1 qq66) rfl
                                            have qq252 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq70 rfl
                                            have qq253 := @RankCircuits.Cash.Proof.mulR ℝ _ qq100 qq18 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq41) qq152 qq150 (RankCircuits.Cash.Proof.node qq152 qq150) qq251 qq252
                                              (@RankCircuits.Cash.Proof.aj ℝ qq2 qq152 qq150)
                                            have qq254 := @RankCircuits.Cash.Proof.ajs ℝ qq2 qq155 (RankCircuits.Cash.Proof.node qq152 qq150)
                                            have qq255 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq250 qq253 qq254
                                            let qq256 := RankCircuits.Cash.Proof.node qq247 qq152
                                            have qq257 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq2 qq247 qq152) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq256 qq150)
                                            let qq258 := RankCircuits.Cash.Proof.node qq245 qq155
                                            have qq259 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq2 qq245 qq155) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq258 qq244)
                                            have qq260 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq256 qq150) (RankCircuits.Cash.Proof.node qq258 qq244)
                                            have qq261 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq257 qq259 qq260
                                            have qq262 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq249 qq255 qq261
                                            have qq263 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq44 qq105 qq262
                                            have qq264 := @RankCircuits.Cash.Proof.left0 ℝ _ qq83 qq224 qq152 RankCircuits.Cash.Proof.z qq224 qq172 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq224)
                                            let qq265 := RankCircuits.Cash.Proof.node qq247 qq224
                                            have qq266 := @RankCircuits.Cash.Proof.right1 ℝ _ qq247 qq152 (RankCircuits.Cash.Proof.node qq83 qq224) qq224 qq265 qq264 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq247 qq224)
                                            have qq267 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq266 qq169 (@RankCircuits.Cash.Proof.azr ℝ qq2 qq265)
                                            have qq268 := @RankCircuits.Cash.Proof.left0 ℝ _ qq81 qq235 qq155 RankCircuits.Cash.Proof.z qq235 qq177 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq235)
                                            have qq269 := @RankCircuits.Cash.Proof.right1 ℝ _ qq245 qq155 (RankCircuits.Cash.Proof.node qq81 qq235) qq235 (RankCircuits.Cash.Proof.node qq245 qq235) qq268
                                              (@RankCircuits.Cash.Proof.aj ℝ qq2 qq245 qq235)
                                            have qq270 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq245 qq235) (RankCircuits.Cash.Proof.node qq234 qq244)
                                            have qq271 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq269 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq234 qq244) qq270
                                            have qq272 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq267 qq271 (@RankCircuits.Cash.Proof.aj ℝ _ qq265 _)
                                            have qq273 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq240 qq263 qq272
                                            have qq274 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq28 (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.realNCeil P) (@Eq.trans ℝ _ qq3 _ (@RankCircuits.Cash.Rules.castIntToNat ℝ _ _)
                                              (@RankCircuits.Cash.Proof.normAtom ℝ _ qq3))) qq233
                                            have qq275 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ qq274 qq28 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq235 qq18)
                                            have qq276 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq130) (@Eq.refl Bool true)
                                            have qq277 := RankCircuits.Cash.Proof.preR qq3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq15)
                                            have qq278 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR qq12 _ _ _ 1 qq277) (@Eq.refl Bool true)
                                            let qq279 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq128
                                            have qq280 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq276 qq278 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq235 qq279)
                                            have qq281 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq280 qq21 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                            have qq282 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq26 qq275 qq281
                                            have qq283 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq130 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have qq284 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Nat.cast U * Nat.cast V) qq235 qq131 qq274 qq283
                                            have qq285 := @RankCircuits.Cash.Proof.left1 ℝ _ qq279 qq235 qq131 RankCircuits.Cash.Proof.z qq279 qq283 (@RankCircuits.Cash.Proof.azr ℝ qq2 qq279)
                                            let qq286 := RankCircuits.Cash.Proof.node qq20 qq18
                                            have qq287 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq285 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq279 qq286)
                                            have qq288 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq282 qq284 qq287
                                            let qq290 := RankCircuits.Cash.Proof.node qq279 qq245
                                            have qq291 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq245 qq279) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq290 qq235)
                                            let qq292 := RankCircuits.Cash.Proof.node qq20 qq234
                                            let qq293 := RankCircuits.Cash.Proof.node qq18 qq244
                                            have qq294 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq234 qq20) (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq244 qq18)
                                              (@RankCircuits.Cash.Proof.aj ℝ qq2 qq292 qq293)
                                            let qq295 := RankCircuits.Cash.Proof.node qq290 qq235
                                            let qq296 := RankCircuits.Cash.Proof.node qq292 qq293
                                            have qq297 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq291 qq294 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq295 qq296)
                                            have qq298 := @RankCircuits.Cash.Proof.aj ℝ qq2 qq265 (RankCircuits.Cash.Proof.node qq295 qq296)
                                            have qq299 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq297 qq298
                                            let qq301 := RankCircuits.Cash.Proof.node qq218 qq235
                                            have qq302 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq2 qq218 qq235) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq290 qq301)
                                            have qq303 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have qq304 := @RankCircuits.Cash.Proof.right0 ℝ _ qq18 qq244 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq13) RankCircuits.Cash.Proof.z qq244 qq303 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq244)
                                            have qq305 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq304 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq292 qq244)
                                            let qq306 := RankCircuits.Cash.Proof.node qq290 qq301
                                            let qq307 := RankCircuits.Cash.Proof.node qq292 qq244
                                            have qq308 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq302 qq305 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq306 qq307)
                                            have qq309 := @RankCircuits.Cash.Proof.aj ℝ qq2 qq265 (RankCircuits.Cash.Proof.node qq306 qq307)
                                            have qq310 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq308 qq309
                                            have qq312 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq128 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have qq313 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have qq314 := @RankCircuits.Cash.Proof.both ℝ _ qq129 qq55 qq279 qq245 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq312 qq313 qq32
                                            have qq315 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have qq316 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq130 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have qq317 := @RankCircuits.Cash.Proof.left1 ℝ _ qq100 qq131 qq235 RankCircuits.Cash.Proof.z qq100 qq316 (@RankCircuits.Cash.Proof.azr ℝ qq2 qq100)
                                            have qq318 := @RankCircuits.Cash.Proof.both ℝ _ qq53 qq179 qq218 qq235 RankCircuits.Cash.Proof.z qq100 qq100 qq315 qq317 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq100)
                                            have qq319 := @RankCircuits.Cash.Proof.both ℝ _ qq182 qq183 qq290 qq301 RankCircuits.Cash.Proof.z qq100 qq100 qq314 qq318 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq100)
                                            have qq320 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq135 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have qq321 := @RankCircuits.Cash.Proof.right1 ℝ _ qq20 qq234 qq136 RankCircuits.Cash.Proof.z qq20 qq320 (@RankCircuits.Cash.Proof.azr ℝ qq2 qq20)
                                            have qq322 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have qq323 := @RankCircuits.Cash.Proof.left1 ℝ _ qq18 qq63 qq244 RankCircuits.Cash.Proof.z qq18 qq322 (@RankCircuits.Cash.Proof.azr ℝ qq2 qq18)
                                            have qq324 := @RankCircuits.Cash.Proof.both ℝ _ qq136 qq111 qq292 qq244 qq20 qq18 qq286 qq321 qq323 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq20 qq18)
                                            have qq325 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node qq182 qq183) (RankCircuits.Cash.Proof.node qq136 qq111) qq306 qq307 qq100 qq286
                                              (RankCircuits.Cash.Proof.node qq100 qq286) qq319 qq324 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq100 qq286)
                                            have qq326 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have qq327 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq141 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have qq328 := @RankCircuits.Cash.Proof.both ℝ _ qq61 qq142 qq247 qq224 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq326 qq327 qq32
                                            have qq329 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.node qq61 qq142) qq99 qq265 RankCircuits.Cash.Proof.z qq99 qq328 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq99)
                                            have qq330 := @RankCircuits.Cash.Proof.aj ℝ qq2 qq99 (RankCircuits.Cash.Proof.node qq100 qq286)
                                            have qq331 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq329 qq325 qq330
                                            have qq333 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have qq334 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq19) (RankCircuits.Cash.Proof.leaf
                                              ⟨0, 1, 0⟩ qq13) qq20 qq18 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq333 qq303 qq32
                                            have qq335 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq98 qq334 qq32
                                            have qq336 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq97 qq335 qq32
                                            have qq338 := fun (qq1 : ¬(1 - q) * (Nat.cast U * Nat.cast V + Nat.cast U) ≤ Nat.cast U * Nat.cast V) => have qq289 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq288
                                              (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq300 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq273 qq289 qq299 :);
                                              have qq311 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ qq215 qq220) qq300 qq310 :);
                                              have qq332 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq188 qq311 qq331 :);
                                              have qq337 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq35 qq332 qq336 :); (RankCircuits.Cash.Proof.hfalse qq337 :)
                                            exact Classical.byContradiction qq338)
    rw [Nat.cast_mul,mul_left_comm (1+t)]
    have q1 : 0 ≤ 1-q := by (set_option backward.isDefEq.respectTransparency false in
                             have qq4 := fun (qq1 : ¬0 ≤ 1 - q) => have qq2 : ((1 - q) : ℝ) < 0 := ((not_le.mp qq1) :); (lt_irrefl _ (by linear_combination hq' + qq2 : (0 : ℝ) < 0) :)
                             exact Classical.byContradiction qq4)
    refine le_trans ?_ (mul_le_mul w u (by positivity) (by positivity))
    rw [mul_mul_mul_comm (1-q)]
    exact mul_le_mul_of_nonneg_right (by (set_option backward.isDefEq.respectTransparency false in
                                          have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                          let qq3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                          have qq4 := @RankCircuits.Cash.Proof.azl ℝ qq3 RankCircuits.Cash.Proof.z
                                          have qq5 := @RankCircuits.Cash.Proof.normNeg _ qq3 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq3) qq4
                                          let qq6 := RankCircuits.Cash.Proof.pre q (nat_lit 1) RankCircuits.Cash.Proof.eps
                                          have qq7 := @RankCircuits.Cash.Proof.azr ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq6)
                                          have qq8 := @RankCircuits.Cash.Proof.normSub _ qq3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 q) qq5 qq7
                                          have qq9 := @RankCircuits.Cash.Proof.certify _ qq3 RankCircuits.Cash.Proof.Kind.gt _ _ _ qq8 hq
                                          let qq10 := (1 + t) * Nat.cast V
                                          have qq11 := @RankCircuits.Cash.Rules.castIntToNat ℝ qq3 ⌈qq10⌉
                                          let qq12 : ℝ := Int.cast ⌈qq10⌉
                                          let qq13 := max qq12 0
                                          have qq14 := Eq.trans qq11 (@RankCircuits.Cash.Proof.normAtom ℝ qq3 qq13)
                                          have qq15 := Eq.trans (RankCircuits.Cash.Rules.realNCeil qq10) qq14
                                          let qq16 : ℝ := max (Int.cast ⌈P⌉) 0
                                          have qq17 := Eq.trans (@RankCircuits.Cash.Rules.castIntToNat ℝ qq3 ⌈P⌉) (@RankCircuits.Cash.Proof.normAtom ℝ qq3 qq16)
                                          have qq18 := Eq.trans (RankCircuits.Cash.Rules.realNCeil P) qq17
                                          let qq19 := RankCircuits.Cash.Proof.pre qq16 (nat_lit 1) RankCircuits.Cash.Proof.eps
                                          have qq20 := @RankCircuits.Cash.Proof.preL _ qq3 qq13 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq19)
                                          have qq21 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq20 (@Eq.refl Bool true)
                                          have qq22 := @RankCircuits.Cash.Proof.normMul _ qq3 _ _ _ _ _ qq15 qq18 qq21
                                          let qq23 := RankCircuits.Cash.Proof.pre qq13 (nat_lit 1) qq19
                                          have qq24 := @RankCircuits.Cash.Proof.preL _ qq3 q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq23)
                                          have qq25 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq24 (@Eq.refl Bool true)
                                          let qq26 := RankCircuits.Cash.Proof.pre qq13 (nat_lit 1) RankCircuits.Cash.Proof.eps
                                          have qq27 := @RankCircuits.Cash.Proof.preL _ qq3 q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq26)
                                          have qq28 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq27 (@Eq.refl Bool true)
                                          let qq29 := RankCircuits.Cash.Proof.pre q (nat_lit 1) qq23
                                          let qq30 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq29
                                          let qq31 := RankCircuits.Cash.Proof.pre q (nat_lit 1) qq26
                                          let qq32 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq31
                                          have qq33 := @RankCircuits.Cash.Proof.mulR _ qq3 _ _ _ _ _ _ qq25 qq28 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq30 qq32)
                                          have qq34 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq23) rfl
                                          have qq35 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq26) rfl
                                          let qq36 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq23
                                          let qq37 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq26
                                          have qq38 := @RankCircuits.Cash.Proof.mulR _ qq3 _ _ _ _ _ _ qq34 qq35 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq36 qq37)
                                          let qq39 := RankCircuits.Cash.Proof.node qq36 qq37
                                          let qq40 := RankCircuits.Cash.Proof.node qq30 qq32
                                          have qq41 := @RankCircuits.Cash.Proof.mulL _ qq3 _ _ _ _ _ _ qq38 qq33 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq39 qq40)
                                          have qq42 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have qq43 := @RankCircuits.Cash.Proof.normNeg _ qq3 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 q) qq42
                                          let qq44 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq6
                                          have qq45 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq44
                                          have qq46 := @RankCircuits.Cash.Proof.normSub _ qq3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) qq43 qq45
                                          have qq47 := @RankCircuits.Cash.Proof.normAdd _ qq3 _ _ _ _ _ qq22 qq15 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq36 qq37)
                                          have qq48 := @RankCircuits.Cash.Proof.normMul _ qq3 _ _ _ _ _ qq46 qq47 qq41
                                          have qq49 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have qq50 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          let qq51 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq26
                                          have qq52 := @RankCircuits.Cash.Proof.both ℝ qq3 qq36 qq37 (RankCircuits.Cash.Proof.leaf
                                            ⟨0, 1, 0⟩ qq23) qq51 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq49 qq50 qq4
                                          have qq53 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have qq54 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          let qq55 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq29
                                          let qq56 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq31
                                          have qq57 := @RankCircuits.Cash.Proof.both ℝ qq3 qq30 qq32 qq55 qq56 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq53 qq54 qq4
                                          have qq58 := @RankCircuits.Cash.Proof.both _ qq3 _ _ _ _ _ _ _ qq52 qq57 qq4
                                          have qq59 := @RankCircuits.Cash.Proof.normNeg _ qq3 _ _ _ qq48 qq58
                                          have qq60 := @RankCircuits.Cash.Proof.right0 ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq23) qq51 qq36 RankCircuits.Cash.Proof.z qq51 qq49 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq51)
                                          have qq61 := @RankCircuits.Cash.Proof.aj ℝ qq3 qq51 (RankCircuits.Cash.Proof.node qq55 qq56)
                                          have qq62 := @RankCircuits.Cash.Proof.right0 _ qq3 _ _ _ _ _ qq60 qq61
                                          have qq63 := @RankCircuits.Cash.Proof.normSub _ qq3 _ _ _ _ _ qq22 qq59 qq62
                                          have qq64 := @RankCircuits.Cash.Proof.certify _ qq3 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq63 w
                                          have qq65 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq27 rfl
                                          have qq66 := @RankCircuits.Cash.Proof.preB _ qq3 q _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq23)
                                          have qq67 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq66 (@Eq.refl Bool true)
                                          have qq68 := @RankCircuits.Cash.Proof.preB _ qq3 q _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq26)
                                          have qq69 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq68 (@Eq.refl Bool true)
                                          let qq70 := RankCircuits.Cash.Proof.pre q (nat_lit 2) qq23
                                          let qq71 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq70
                                          let qq72 := RankCircuits.Cash.Proof.pre q (nat_lit 2) qq26
                                          let qq73 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq72
                                          have qq74 := @RankCircuits.Cash.Proof.mulR _ qq3 _ _ _ _ _ _ qq67 qq69 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq71 qq73)
                                          have qq75 := @RankCircuits.Cash.Proof.ajs ℝ qq3 qq32 (RankCircuits.Cash.Proof.node qq71 qq73)
                                          have qq76 := @RankCircuits.Cash.Proof.mulR _ qq3 _ _ _ _ _ _ qq65 qq74 qq75
                                          have qq77 := @RankCircuits.Cash.Proof.hmul _ qq3 _ _ _ _ _ qq9 qq64 qq76
                                          have qq78 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq6) rfl
                                          have qq79 := @RankCircuits.Cash.Proof.normMul _ qq3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq3 3) (@RankCircuits.Cash.Proof.normAtom ℝ qq3 q) qq78
                                          have qq80 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq6 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                                          have qq81 := @RankCircuits.Cash.Proof.normNeg _ qq3 _ _ _ qq79 qq80
                                          have qq82 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ qq6)
                                          have qq83 := @RankCircuits.Cash.Proof.normSub _ qq3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) qq81 qq82
                                          have qq84 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq6) rfl
                                          have qq85 := @RankCircuits.Cash.Proof.epsL ℝ qq3 RankCircuits.Cash.Proof.eps
                                          have qq86 := @RankCircuits.Cash.Proof.preB _ qq3 q _ _ _ 1 1 qq85
                                          have qq87 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq86 rfl
                                          let qq88 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (RankCircuits.Cash.Proof.pre q (nat_lit 2) RankCircuits.Cash.Proof.eps)
                                          have qq89 := @RankCircuits.Cash.Proof.mulR _ qq3 _ _ _ _ _ _ qq84 qq87 (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq44 qq88)
                                          have qq90 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq85 rfl
                                          have qq91 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq6) rfl
                                          have qq92 := @RankCircuits.Cash.Proof.mulR _ qq3 _ _ _ _ _ _ qq90 qq91 qq45
                                          have qq93 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq88
                                          have qq94 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq6 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                          have qq95 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq88) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq6)
                                          have qq96 := @RankCircuits.Cash.Proof.both _ qq3 _ _ _ _ _ _ _ qq93 qq94 qq95
                                          have qq97 := @RankCircuits.Cash.Proof.mulL _ qq3 _ _ _ _ _ _ qq92 qq89 qq96
                                          have qq98 := @RankCircuits.Cash.Proof.normMul _ qq3 _ _ _ _ _ qq46 qq46 qq97
                                          have qq99 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have qq100 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 (RankCircuits.Cash.Proof.pre q 2 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have qq101 := @RankCircuits.Cash.Proof.both _ qq3 _ _ _ _ _ _ _ qq99 qq100 qq4
                                          have qq102 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq6 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have qq103 := @RankCircuits.Cash.Proof.both _ qq3 _ _ _ _ _ _ _ qq101 qq102 qq4
                                          have qq104 := @RankCircuits.Cash.Proof.normNeg _ qq3 _ _ _ qq98 qq103
                                          have qq105 := @RankCircuits.Cash.Proof.azl ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q 2 RankCircuits.Cash.Proof.eps))
                                          have qq106 := @RankCircuits.Cash.Proof.right0 _ qq3 _ _ _ _ _ qq99 qq105
                                          have qq107 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq6 (⟨0, 3, 0⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have qq108 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q 2 RankCircuits.Cash.Proof.eps)) qq44
                                          have qq109 := @RankCircuits.Cash.Proof.both _ qq3 _ _ _ _ _ _ _ qq106 qq107 qq108
                                          have qq110 := @RankCircuits.Cash.Proof.normSub _ qq3 _ _ _ _ _ qq83 qq104 qq109
                                          have qq112 := @RankCircuits.Cash.Proof.normNeg _ qq3 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq3) qq4
                                          have qq113 := @RankCircuits.Cash.Proof.normSub ℝ qq3 qq13 0 qq37 RankCircuits.Cash.Proof.z qq37 (@RankCircuits.Cash.Proof.normAtom ℝ qq3 qq13) qq112 (@RankCircuits.Cash.Proof.azr ℝ qq3 qq37)
                                          have qq114 := @And.right (qq12 ≤ qq13) (0 ≤ qq13 ∧ (qq13 = qq12 ∨ qq13 = 0)) (@RankCircuits.Cash.Rules.max_rule ℝ qq3 qq12 0)
                                          have qq115 := @RankCircuits.Cash.Proof.certify ℝ qq3 RankCircuits.Cash.Proof.Kind.ge 0 qq13 qq37 qq113 (And.left qq114)
                                          let qq116 := RankCircuits.Cash.Proof.pre P (nat_lit 1) RankCircuits.Cash.Proof.eps
                                          have qq117 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq116 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have qq118 := @RankCircuits.Cash.Proof.normNeg _ qq3 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 P) qq117
                                          let qq119 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq19
                                          have qq120 := @RankCircuits.Cash.Proof.aj ℝ qq3 qq119 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq116)
                                          have qq121 := @RankCircuits.Cash.Proof.normSub _ qq3 _ _ _ _ _ qq18 qq118 qq120
                                          have qq122 := @RankCircuits.Cash.Proof.certify _ qq3 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq121 (And.left hv)
                                          let qq123 := RankCircuits.Cash.Proof.pre t (nat_lit 1) RankCircuits.Cash.Proof.eps
                                          let qq124 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq123
                                          have qq125 := @RankCircuits.Cash.Proof.normSub _ qq3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 t) qq5 (@RankCircuits.Cash.Proof.azr ℝ qq3 qq124)
                                          have qq126 := @RankCircuits.Cash.Proof.certify _ qq3 RankCircuits.Cash.Proof.Kind.gt _ _ _ qq125 ht
                                          have qq127 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq123 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have qq128 := @RankCircuits.Cash.Proof.normNeg _ qq3 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 t) qq127
                                          have qq129 := @RankCircuits.Cash.Proof.ajs ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq116) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq123)
                                          have qq130 := @RankCircuits.Cash.Proof.normSub _ qq3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 P) qq128 qq129
                                          have qq131 := @RankCircuits.Cash.Proof.certify _ qq3 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq130 ht'
                                          have qq132 := @RankCircuits.Cash.Proof.azl ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq116)
                                          have qq133 := @RankCircuits.Cash.Proof.right0 _ qq3 _ _ _ _ _ qq127 qq132
                                          have qq134 := @RankCircuits.Cash.Proof.hadd _ qq3 _ _ _ _ _ qq126 qq131 qq133
                                          have qq135 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq116 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have qq136 := @RankCircuits.Cash.Proof.left1 ℝ qq3 qq119 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq116) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq116) RankCircuits.Cash.Proof.z qq119 qq135
                                            (@RankCircuits.Cash.Proof.azr ℝ qq3 qq119)
                                          have qq137 := @RankCircuits.Cash.Proof.hadd ℝ qq3 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.Proof.node qq119 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq116))
                                            (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq116) qq119 qq122 qq134 qq136
                                          have qq138 := @RankCircuits.Cash.Proof.hmul _ qq3 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq115 qq137 qq21
                                          have qq139 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq19) rfl
                                          have qq140 := @RankCircuits.Cash.Proof.preR _ qq3 qq16 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq123)
                                          have qq141 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq140 rfl
                                          let qq142 := RankCircuits.Cash.Proof.pre qq16 (nat_lit 1) qq123
                                          have qq143 := @RankCircuits.Cash.Proof.aj ℝ qq3 qq119 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq142)
                                          have qq144 := @RankCircuits.Cash.Proof.mulL _ qq3 _ _ _ _ _ _ qq139 qq141 qq143
                                          have qq145 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq124
                                          have qq146 := @RankCircuits.Cash.Proof.normAdd _ qq3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) (@RankCircuits.Cash.Proof.normAtom ℝ qq3 t) qq145
                                          have qq147 := @RankCircuits.Cash.Proof.normMul _ qq3 _ _ _ _ _ qq146 qq18 qq144
                                          have qq148 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have qq149 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq142 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          let qq150 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq19
                                          let qq151 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq142
                                          have qq152 := @RankCircuits.Cash.Proof.both ℝ qq3 qq119 (RankCircuits.Cash.Proof.leaf
                                            ⟨1, 0, 0⟩ qq142) qq150 qq151 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq148 qq149 qq4
                                          have qq153 := @RankCircuits.Cash.Proof.normNeg _ qq3 _ _ _ qq147 qq152
                                          have qq154 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node qq150 qq37) qq151
                                          have qq155 := @RankCircuits.Cash.Proof.right0 _ qq3 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq37 qq150) qq154
                                          have qq156 := @RankCircuits.Cash.Proof.normSub _ qq3 _ _ _ _ _ qq15 qq153 qq155
                                          have qq157 := @RankCircuits.Cash.Proof.certify _ qq3 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq156 (And.left hu)
                                          have qq158 := @RankCircuits.Cash.Proof.right1 ℝ qq3 qq150 qq37 qq36 qq39 (RankCircuits.Cash.Proof.node qq150 qq39) (@RankCircuits.Cash.Proof.aj ℝ qq3 qq36 qq37)
                                            (@RankCircuits.Cash.Proof.aj ℝ qq3 qq150 qq39)
                                          have qq159 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node qq150 qq39) qq151
                                          have qq160 := @RankCircuits.Cash.Proof.right0 _ qq3 _ _ _ _ _ qq158 qq159
                                          have qq161 := @RankCircuits.Cash.Proof.hadd _ qq3 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq138 qq157 qq160
                                          have qq162 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                          have qq163 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
                                          have qq164 := @RankCircuits.Cash.Proof.normPowOne _ qq3 _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq3 10)
                                          have qq165 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) qq85 rfl
                                          have qq166 := @RankCircuits.Cash.Proof.powDouble _ qq3 _ _ _ _ qq164 qq165
                                          have qq167 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) qq85 rfl
                                          have qq168 := @RankCircuits.Cash.Proof.powSucc _ qq3 _ _ _ _ _ qq166 (@RankCircuits.Cash.Proof.normNat ℝ qq3 10) qq167
                                          have qq169 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) qq85 rfl
                                          have qq170 := @RankCircuits.Cash.Proof.powDouble _ qq3 _ _ _ _ qq168 qq169
                                          have qq171 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) qq85 rfl
                                          have qq172 := @RankCircuits.Cash.Proof.invConst _ qq3 _ _ _ qq170 qq171
                                          have qq173 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) qq85 rfl
                                          have qq174 := @RankCircuits.Cash.Proof.normMul _ qq3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) qq172 qq173
                                          have qq175 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) qq44
                                          have qq176 := @RankCircuits.Cash.Proof.normSub _ qq3 _ _ _ _ _ (Eq.trans qq163 qq174) qq43 qq175
                                          have qq177 := @RankCircuits.Cash.Proof.certify _ qq3 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq176 hq'
                                          have qq178 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨1000000, 0, 0⟩) rfl
                                          have qq179 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) qq85 rfl
                                          have qq180 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq6) rfl
                                          have qq181 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq6)
                                          have qq182 := @RankCircuits.Cash.Proof.mulL _ qq3 _ _ _ _ _ _ qq179 qq180 qq181
                                          have qq183 := @RankCircuits.Cash.Proof.hmul _ qq3 _ _ _ _ _ qq177 qq178 qq182
                                          have qq184 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq6) rfl
                                          have qq185 := @RankCircuits.Cash.Proof.hmul _ qq3 _ _ _ _ _ qq9 qq178 qq184
                                          have qq186 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ qq6) qq124
                                          have qq187 := @RankCircuits.Cash.Proof.hadd _ qq3 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq185 qq126 qq186
                                          have qq188 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq6 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                          have qq189 := @RankCircuits.Cash.Proof.right0 _ qq3 _ _ _ _ _ qq188 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq124)
                                          have qq190 := @RankCircuits.Cash.Proof.left1 _ qq3 _ _ _ _ _ qq189 qq145
                                          have qq191 := @RankCircuits.Cash.Proof.hadd _ qq3 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq183 qq187 qq190
                                          have qq192 := @RankCircuits.Cash.Proof.hmul _ qq3 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq191 qq137 qq144
                                          have qq193 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have qq194 := @RankCircuits.Cash.Proof.left0 ℝ qq3 qq150 qq39 qq119 RankCircuits.Cash.Proof.z qq39 qq193 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq39)
                                          have qq195 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq142 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have qq196 := @RankCircuits.Cash.Proof.both ℝ qq3 (RankCircuits.Cash.Proof.node qq150 qq39) qq151 qq119 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq142) qq39 RankCircuits.Cash.Proof.z qq39 qq194 qq195
                                            (@RankCircuits.Cash.Proof.azr ℝ qq3 qq39)
                                          have qq197 := @RankCircuits.Cash.Proof.hadd _ qq3 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq161 qq192 qq196
                                          have qq198 := @RankCircuits.Cash.Proof.preL _ qq3 q _ _ _ 2 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq23)
                                          have qq199 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq198 (@Eq.refl Bool true)
                                          have qq200 := @RankCircuits.Cash.Proof.preL _ qq3 q _ _ _ 2 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq26)
                                          have qq201 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq200 (@Eq.refl Bool true)
                                          let qq202 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq70
                                          let qq203 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq72
                                          have qq204 := @RankCircuits.Cash.Proof.mulR _ qq3 _ _ _ _ _ _ qq199 qq201 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq202 qq203)
                                          let qq205 := RankCircuits.Cash.Proof.node qq202 qq203
                                          have qq206 := @RankCircuits.Cash.Proof.mulL _ qq3 _ _ _ _ _ _ qq204 qq33 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq205 qq40)
                                          have qq208 := @RankCircuits.Cash.Proof.left0 ℝ qq3 qq150 qq37 qq119 RankCircuits.Cash.Proof.z qq37 qq193 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq37)
                                          have qq209 := @RankCircuits.Cash.Proof.both ℝ qq3 (RankCircuits.Cash.Proof.node qq150 qq37) qq151 qq119 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq142) qq37 RankCircuits.Cash.Proof.z qq37 qq208 qq195
                                            (@RankCircuits.Cash.Proof.azr ℝ qq3 qq37)
                                          have qq210 := @RankCircuits.Cash.Proof.hadd _ qq3 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq157 qq192 qq209
                                          have qq211 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨999999, 0, 0⟩) rfl
                                          have qq212 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨999999, 0, 0⟩) (⟨999999, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq6) rfl
                                          have qq213 := @RankCircuits.Cash.Proof.hmul _ qq3 _ _ _ _ _ qq9 qq211 qq212
                                          have qq214 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq6 (⟨0, 1000000, 0⟩) (⟨999999, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have qq215 := @RankCircuits.Cash.Proof.left1 _ qq3 _ _ _ _ _ qq214 qq45
                                          have qq216 := @RankCircuits.Cash.Proof.hadd _ qq3 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq183 qq213 qq215
                                          have qq217 := @RankCircuits.Cash.Proof.mulL ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq44 qq37 qq37 qq32 (RankCircuits.Cash.Proof.node qq37 qq32) qq35 qq28
                                            (@RankCircuits.Cash.Proof.aj ℝ qq3 qq37 qq32)
                                          have qq218 := @RankCircuits.Cash.Proof.hmul _ qq3 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq216 qq210 qq217
                                          have qq219 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq27 rfl
                                          have qq220 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq68 rfl
                                          have qq221 := @RankCircuits.Cash.Proof.mulR ℝ qq3 qq37 qq32 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq6) qq56 qq203 (RankCircuits.Cash.Proof.node qq203 qq56) qq219 qq220
                                            (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq56 qq203)
                                          have qq222 := @RankCircuits.Cash.Proof.hmul _ qq3 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq9 qq218 qq221
                                          have qq223 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨3, 0, 0⟩) rfl
                                          have qq224 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq72) (@Eq.refl Bool true)
                                          have qq225 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq31) (@Eq.refl Bool true)
                                          let qq226 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 3, d := nat_lit 0 } qq72
                                          let qq227 := RankCircuits.Cash.Proof.leaf { p := nat_lit 3, n := nat_lit 0, d := nat_lit 0 } qq31
                                          have qq228 := @RankCircuits.Cash.Proof.mulL _ qq3 _ _ _ _ _ _ qq224 qq225 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq226 qq227)
                                          have qq229 := @RankCircuits.Cash.Proof.hmul _ qq3 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq222 qq223 qq228
                                          have qq230 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq31 (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                          let qq231 := RankCircuits.Cash.Proof.leaf { p := nat_lit 4, n := nat_lit 0, d := nat_lit 0 } qq31
                                          have qq232 := @RankCircuits.Cash.Proof.left1 _ qq3 _ _ _ _ _ qq230 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq55 qq231)
                                          have qq233 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node qq226 qq51) (RankCircuits.Cash.Proof.node qq55 qq231)
                                          have qq234 := @RankCircuits.Cash.Proof.both _ qq3 _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq51 qq226) qq232 qq233
                                          have qq235 := @RankCircuits.Cash.Proof.hadd _ qq3 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq64 qq229 qq234
                                          have qq236 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq31 (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                          have qq237 := @RankCircuits.Cash.Proof.both ℝ qq3 qq30 qq32 qq55 qq231 RankCircuits.Cash.Proof.z qq227 qq227 qq53 qq236 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq227)
                                          have qq238 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq72 (⟨0, 1, 0⟩) (⟨0, 3, 0⟩) (⟨0, 4, 0⟩) rfl
                                          let qq239 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 4, d := nat_lit 0 } qq72
                                          have qq240 := @RankCircuits.Cash.Proof.left1 _ qq3 _ _ _ _ _ qq238 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq202 qq239)
                                          let qq241 := RankCircuits.Cash.Proof.node qq202 qq239
                                          have qq242 := @RankCircuits.Cash.Proof.right0 _ qq3 _ _ _ _ _ qq240 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq241 qq51)
                                          have qq243 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node qq241 qq51) qq227
                                          have qq244 := @RankCircuits.Cash.Proof.both _ qq3 _ _ _ _ _ _ _ qq242 qq237 qq243
                                          have qq246 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq31) (@Eq.refl Bool true)
                                          have qq247 := @RankCircuits.Cash.Proof.mulR ℝ qq3 qq37 qq32 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq37 qq32 (RankCircuits.Cash.Proof.node qq37 qq32) qq35 qq246
                                            (@RankCircuits.Cash.Proof.aj ℝ qq3 qq37 qq32)
                                          have qq248 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨0, 3, 0⟩) (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) qq27 rfl
                                          have qq249 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨0, 3, 0⟩) (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) qq68 rfl
                                          let qq250 := RankCircuits.Cash.Proof.leaf { p := nat_lit 3, n := nat_lit 0, d := nat_lit 0 } qq72
                                          have qq251 := @RankCircuits.Cash.Proof.ajs ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ qq31) qq250
                                          have qq252 := @RankCircuits.Cash.Proof.mulR _ qq3 _ _ _ _ _ _ qq248 qq249 qq251
                                          have qq253 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq31 (⟨0, 1, 0⟩) (⟨0, 3, 0⟩) (⟨0, 4, 0⟩) rfl
                                          let qq254 := RankCircuits.Cash.Proof.node qq250 qq37
                                          have qq255 := @RankCircuits.Cash.Proof.aj ℝ qq3 qq254 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ qq31)
                                          have qq256 := @RankCircuits.Cash.Proof.both _ qq3 _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq37 qq250) qq253 qq255
                                          have qq257 := @RankCircuits.Cash.Proof.mulL _ qq3 _ _ _ _ _ _ qq247 qq252 qq256
                                          have qq258 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨999997, 0, 0⟩) rfl
                                          have qq259 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨999997, 0, 0⟩) (⟨999997, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq6) rfl
                                          have qq260 := @RankCircuits.Cash.Proof.hmul _ qq3 _ _ _ _ _ qq9 qq258 qq259
                                          have qq261 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq6 (⟨0, 1000000, 0⟩) (⟨999997, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                                          have qq262 := @RankCircuits.Cash.Proof.left1 _ qq3 _ _ _ _ _ qq261 qq82
                                          have qq263 := @RankCircuits.Cash.Proof.hadd _ qq3 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq183 qq260 qq262
                                          have qq264 := @RankCircuits.Cash.Proof.hmul _ qq3 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq263 qq218 qq257
                                          have qq265 := @RankCircuits.Cash.Proof.hmul _ qq3 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq9 qq210 qq219
                                          have qq266 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨2, 0, 0⟩) rfl
                                          have qq267 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq31) rfl
                                          have qq268 := @RankCircuits.Cash.Proof.hmul ℝ qq3 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt qq56 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                            (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq31) qq265 qq266 qq267
                                          have qq269 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq31 (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 2, 0⟩) rfl
                                          have qq270 := @RankCircuits.Cash.Proof.aj ℝ qq3 qq254 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq31)
                                          have qq271 := @RankCircuits.Cash.Proof.right1 _ qq3 _ _ _ _ _ qq269 qq270
                                          have qq272 := @RankCircuits.Cash.Proof.hadd _ qq3 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq268 qq264 qq271
                                          have qq273 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq72 (⟨0, 4, 0⟩) (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have qq274 := @RankCircuits.Cash.Proof.left1 ℝ qq3 qq202 qq239 qq250 qq203 qq205 qq273 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq202 qq203)
                                          have qq275 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have qq276 := @RankCircuits.Cash.Proof.both ℝ qq3 qq241 qq51 qq250 qq37 qq205 RankCircuits.Cash.Proof.z qq205 qq274 qq275 (@RankCircuits.Cash.Proof.azr ℝ qq3 qq205)
                                          have qq277 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq31 (⟨3, 0, 0⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have qq278 := @RankCircuits.Cash.Proof.both ℝ qq3 (RankCircuits.Cash.Proof.node qq241 qq51) qq227 qq254 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq31) qq205 qq56
                                            (RankCircuits.Cash.Proof.node qq205 qq56) qq276 qq277 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq205 qq56)
                                          have qq280 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have qq281 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have qq282 := @RankCircuits.Cash.Proof.both ℝ qq3 qq71 qq73 qq202 qq203 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq280 qq281 qq4
                                          have qq283 := @RankCircuits.Cash.Proof.both ℝ qq3
                                            (RankCircuits.Cash.Proof.node qq71 qq73) qq32 qq205 qq56 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq282 qq54 qq4
                                          have qq285 := fun (qq1 : ¬1 - 3 * q ≤ (1 - q) * (1 - q)) => have qq111 := (@RankCircuits.Cash.Proof.certify _ qq3 RankCircuits.Cash.Proof.Kind.gt _ _ _ qq110
                                            (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq207 := (@RankCircuits.Cash.Proof.hmul _ qq3 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq111 qq197 qq206 :);
                                            have qq245 := (@RankCircuits.Cash.Proof.hadd _ qq3 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq207 qq235 qq244 :);
                                            have qq279 := (@RankCircuits.Cash.Proof.hadd _ qq3 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq245 qq272 qq278 :);
                                            have qq284 := (@RankCircuits.Cash.Proof.hadd _ qq3 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq77 qq279 qq283 :); (@RankCircuits.Cash.Proof.hfalse _ qq3 qq284 :)
                                          exact Classical.byContradiction qq285)) (by positivity)

open Filter Topology

lemma trim {q : ℝ} (hq : 0 < q) (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 1 - q ≤ r^n := by
  refine Eventually.exists (f := 𝓝[<] 1) ?_
  have e : ∀ᶠ r in 𝓝 (1:ℝ), 1-q < r^n :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by simp [hq])
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one,eventually_nhdsWithin_of_eventually_nhds e]
    with r hr w using ⟨hr.1,hr.2,w.le⟩

omit [Fintype ι] in
lemma assign {m n k : ℕ} {T : Type} [Finite T]
    (h : (m * (n:ℝ))^s.axes.card * k ≤ Nat.card T) :
    Nonempty (Square s m n × Fin k ↪ T) := by
  let := Fintype.ofFinite T
  refine Function.Embedding.nonempty_of_card_le ?_
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
    Nat.card_prod,Nat.card_fin,card_square]
  exact_mod_cast h

/-- The block hypotheses pay for disjoint labeled batches, including
the `(1+t)^d` factor for row supply. -/
lemma exists_good (g : s.Valid) (e : B.Valid s 1) :
    ∃ L : Grid s B, L.Good := by
  obtain ⟨U,V,H,v,u,h,d,p⟩ :=
    sizes g.q_pos g.q_le g.P_ge e.t_pos e.t_le
  have v' := g.P_pos.trans_le v
  have u' : (0:ℝ) < U := lt_of_lt_of_le (by have := e.t_pos; positivity) u
  let D := (H * (V:ℝ))^s.axes.card
  let F := ((H + (U:ℝ))*U)^s.axes.card
  have hD : 0 < D := by unfold D; positivity
  have hF : 0 < F := by unfold F; positivity
  have hb : 0 ≤ B.load := by
    have := e.Rx_pos
    have := e.Ry_pos
    have := e.t_pos
    unfold Block.load
    positivity
  have p1 : 1 ≤ s.P := le_trans (by norm_num) g.P_big
  have dx : D ≤ s.P^100 := by
    refine (pow_le_pow_left₀ (by positivity) d _).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ p1 (by have := g.axes_card; omega)
  have hx := columns g.q_pos p1 g.P_ge dx (by positivity) e.cols
  have fr := fraction g.q_pos g.q_le (by positivity) g.axes_card p
  obtain ⟨l,m,vx,vy,earn,sz,rr⟩ :=
    round g.q_pos g.q_le hD hF (by positivity) (by positivity) hb hx
      fun n => rows hD hF (by positivity) hb fr (e.rows (Nat.card_pos_iff.mp n).1)
  obtain ⟨r,r0,r1,rt⟩ := trim g.q_pos (dim ι)
  obtain ⟨col⟩ := assign vx
  unfold F at vy
  rw [← Nat.cast_add] at vy
  obtain ⟨row⟩ := assign vy
  exact ⟨⟨U,V,H,l,m,r,col,row⟩,g,e,v,u,r0,r1,rt,earn,sz,rr⟩

end Grid
end ACT
end OAI.NumberTheory.EllipticRank.Apex
