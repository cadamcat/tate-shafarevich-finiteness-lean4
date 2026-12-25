-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Housing.Block

@[expose] public section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

namespace Pack
open OAI.NumberTheory.EllipticRank Wind Apex ACT

variable {e : Env} {S : Stock e.d} (M : Pack e S) {U : Type} [Finite U] (h : U → ℝ)

variable (v : e.Valid)
include v

theorem range (hf : Fits e S) (hh : ∀ d, |h d| ≤ 1) :
    (M.prob h).Range ((1 - e.s^2)*e.delta) ((1 + e.s^2)*e.delta) := by
  rintro ⟨x,d⟩ y ⟨z,d'⟩ ⟨hd,he⟩ p hp q hq hz hu
  change d = d' at hd
  subst d'
  obtain ⟨hl,hr⟩ := M.out_good.gate.range v hf (hh d) he hp hq hz hu
  have hs : e.s^8 ≤ e.s^2 := by (set_option backward.isDefEq.respectTransparency false in
                                 let qq3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                 let qq4 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast e.d) 2 RankCircuits.Cash.Proof.eps
                                 let qq5 := RankCircuits.Cash.Proof.pre e.s 1 qq4
                                 let qq6 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq5
                                 let qq7 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq6) 1 RankCircuits.Cash.Proof.eps
                                 let qq8 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq7
                                 have qq9 := @RankCircuits.Cash.L.linkAtom ℝ qq3 RankCircuits.Cash.L.Rules.realLaw qq6
                                 have qq10 := @RankCircuits.Cash.L.linkOne ℝ qq3 RankCircuits.Cash.L.Rules.realLaw
                                 have qq11 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have qq12 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq11 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq6)
                                 have qq14 := RankCircuits.Cash.Proof.preR e.s _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq4)
                                 have qq15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq14 rfl
                                 let qq17 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq4
                                 have qq18 := @RankCircuits.Cash.Proof.epsL ℝ qq3 RankCircuits.Cash.Proof.eps
                                 have qq19 := RankCircuits.Cash.Proof.preB (Nat.cast e.d) _ _ _ 1 1 qq18
                                 have qq20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq19 rfl
                                 let qq22 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast e.d) 1 RankCircuits.Cash.Proof.eps
                                 let qq23 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq22
                                 have qq24 := @RankCircuits.Cash.L.linkAtom ℝ qq3 RankCircuits.Cash.L.Rules.realLaw qq23
                                 have qq25 := @RankCircuits.Cash.L.linkAtom ℝ qq3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                 have qq26 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨8, 0, 0⟩) rfl
                                 have qq27 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨125, 0, 0⟩) rfl
                                 have qq28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨125, 0, 0⟩) (⟨1000, 0, 0⟩) qq18 rfl
                                 have qq29 := @RankCircuits.Cash.L.linkAtom ℝ qq3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                 have qq30 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨4, 0, 0⟩) rfl
                                 have qq31 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨2, 0, 0⟩) rfl
                                 have qq32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) qq18 rfl
                                 have qq33 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                 have qq34 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) (@RankCircuits.Cash.L.linkAtom ℝ _ _ _)
                                   (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ qq18 rfl)
                                   (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) qq29 qq30 qq31 qq32 qq33
                                 have qq35 := @RankCircuits.Cash.Proof.ajs ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have qq36 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ qq34 qq25 qq26 qq27 qq28 qq35
                                 have qq37 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 RankCircuits.Cash.Proof.eps (⟨0, 1000, 0⟩) (⟨1000, 0, 0⟩) rfl
                                 have qq38 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps) qq23 (RankCircuits.Cash.Proof.leaf
                                   ⟨1000, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z qq23 qq37 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq23)
                                 have qq39 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨1000, 0, 0⟩) rfl
                                 have qq40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) qq18 rfl
                                 have qq41 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨1, 0, 0⟩) rfl
                                 have qq42 := RankCircuits.Cash.L.posScaleD _ _ _ 1 qq39 qq40 (RankCircuits.Cash.L.packD _ _ qq41)
                                 have qq43 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨1, 0, 999⟩) rfl
                                 have qq44 := @RankCircuits.Cash.Proof.normAtom ℝ qq3 (Nat.cast e.d)
                                 have qq45 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 RankCircuits.Cash.Proof.eps (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
                                 have qq46 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq3 1000) qq45
                                 have qq47 := @RankCircuits.Cash.Proof.ajs ℝ qq3 qq23 (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps)
                                 have qq48 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq44 qq46 qq47
                                 have qq49 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq48 (And.left (Env.Valid.scales v))
                                 have qq50 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq51 := @RankCircuits.Cash.Proof.azl ℝ qq3 RankCircuits.Cash.Proof.z
                                 have qq52 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq37 qq50 qq51
                                 have qq53 := RankCircuits.Cash.L.negD _ _ 5 qq52 (RankCircuits.Cash.L.packD _ _ qq49)
                                 have qq54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) qq18 rfl
                                 have qq55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq22) rfl
                                 have qq56 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq54 qq55 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have qq57 := RankCircuits.Cash.L.posScaleD _ _ _ 6 qq43 qq56 qq53
                                 have qq58 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq59 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq22 (⟨0, 1, 999⟩) (⟨1, 0, 999⟩) rfl
                                 have qq60 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq58 qq59 qq51
                                 have qq61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) qq18 rfl
                                 have qq62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq22) rfl
                                 have qq63 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps) qq23
                                 have qq64 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq61 qq62 qq63
                                 have qq65 := RankCircuits.Cash.L.posScaleD _ _ _ 5 qq39 qq64 (RankCircuits.Cash.L.negD _ _ _ qq60 qq57)
                                 have qq66 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                 have qq67 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 let qq68 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq23) 1 RankCircuits.Cash.Proof.eps
                                 let qq69 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq68
                                 have qq70 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq67 (@RankCircuits.Cash.Proof.azr ℝ qq3 qq69)
                                 have qq71 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq70 qq66 (@RankCircuits.Cash.Proof.azr ℝ qq3 qq69)
                                 let qq72 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node qq69 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have qq74 := fun (qq21 : RankCircuits.Cash.L.D qq23 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ qq24 qq36 qq38 qq71 _ _ _ _ qq21 qq42 qq65 (@RankCircuits.Cash.L.topD ℝ qq3 qq72)
                                   (@Eq.refl Bool true)
                                 have qq76 := fun (qq16 : RankCircuits.Cash.L.D qq17 6) => RankCircuits.Cash.L.Product.conflict _ _ _ qq20 _ _ _ (RankCircuits.Cash.L.refute _ _ qq74) (RankCircuits.Cash.L.refute _ _ qq74) qq16 rfl
                                 have qq77 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq3) qq51
                                 let qq78 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 1 RankCircuits.Cash.Proof.eps)
                                 have qq79 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 e.s) qq77 (@RankCircuits.Cash.Proof.azr ℝ qq3 qq78)
                                 have qq80 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq79 (And.left (And.right (Env.Valid.scales v)))
                                 have qq82 := fun (qq13 : RankCircuits.Cash.L.D qq6 6) => RankCircuits.Cash.L.Product.conflict _ _ _ qq15 _ 1 _ (RankCircuits.Cash.L.refute _ _ qq76) (RankCircuits.Cash.L.packD _ _ qq80) qq13 rfl
                                 have qq83 := @RankCircuits.Cash.L.topD ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                 have qq84 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ qq44) qq20
                                 have qq85 := @RankCircuits.Cash.Proof.normMul ℝ _ ((Nat.cast e.d ^ 2 : ℝ) :) e.s qq17 qq78 qq6 qq84 (@RankCircuits.Cash.Proof.normAtom ℝ qq3 e.s) qq15
                                 have qq86 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq87 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Nat.cast e.d ^ 2 * e.s :) qq6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq5) qq85 qq86
                                 have qq88 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) qq87 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have qq89 := And.left (And.right (And.right (Env.Valid.scales v)))
                                 have qq90 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq88 qq89
                                 have qq91 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have qq92 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq5) (RankCircuits.Cash.Proof.leaf
                                   ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq6 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq58 qq91 qq51
                                 have qq93 := RankCircuits.Cash.L.negD _ _ 5 qq92 (RankCircuits.Cash.L.packD _ _ qq90)
                                 have qq95 := fun (qq2 : RankCircuits.Cash.L.D qq8 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ qq9 qq10 qq12 (@RankCircuits.Cash.Proof.azr ℝ qq3 qq8) _ _ 6 _
                                   (RankCircuits.Cash.L.refute _ _ qq82) qq83 qq93 qq2 rfl
                                 have qq96 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq97 := RankCircuits.Cash.L.negD _ _ _ qq96 (RankCircuits.Cash.L.refute _ _ qq95)
                                 let qq98 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq7
                                 have qq99 := @RankCircuits.Cash.L.unpackD ℝ qq3 qq98 RankCircuits.Cash.Proof.Kind.ge qq97
                                 have qq100 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨100000000, 0, 69314718⟩) rfl
                                 have qq101 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have qq102 := @RankCircuits.Cash.Proof.azr ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                                 have qq103 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq101 qq102
                                 have qq104 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ qq29 qq103)
                                 have qq105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) qq18 rfl
                                 have qq106 := @RankCircuits.Cash.Proof.epsR ℝ qq3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 have qq107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) qq106 rfl
                                 have qq108 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq105 qq107 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have qq109 := RankCircuits.Cash.L.posScaleD _ _ _ 1 qq100 qq108 qq104
                                 have qq110 := @RankCircuits.Cash.L.unpackD ℝ qq3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                                   (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt qq109
                                 have qq111 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨427504694996232486039, 0, 446424999999⟩) rfl
                                 have qq112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨427504694996232486039, 0, 446424999999⟩) (⟨427504694996232486039, 0, 446424999999⟩) qq18 rfl
                                 have qq113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨427504694996232486039, 0, 446424999999⟩) (⟨0, 24670355801124, 17856⟩) qq106 rfl
                                 have qq114 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq112 qq113 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have qq115 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq110 qq111 qq114
                                 have qq118 := fun (qq116 : RankCircuits.Cash.L.D qq72 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ qq24 qq36 qq38 qq71 _ _ _ _ (@RankCircuits.Cash.L.topD ℝ qq3 qq23) qq42 qq65 qq116 rfl
                                 have qq119 := @RankCircuits.Cash.L.unpackD ℝ qq3 qq72 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ qq118)
                                 have qq120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨2, 0, 0⟩) (⟨0, 6, 0⟩) qq106 rfl
                                 have qq121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq68) (@Eq.refl Bool true)
                                 have qq122 := @RankCircuits.Cash.Proof.epsR ℝ qq3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 have qq123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) qq122 rfl
                                 let qq124 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq68
                                 have qq125 := @RankCircuits.Cash.Proof.aj ℝ qq3 qq124 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have qq126 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq121 qq123 qq125
                                 have qq127 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node qq124 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have qq128 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq126 qq120 qq127
                                 have qq129 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq119 qq31 qq128
                                 have qq130 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 24670355801124, 17856⟩) (⟨0, 6, 0⟩) (⟨0, 24670355908266, 17856⟩) rfl
                                 have qq131 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 446424999999⟩ RankCircuits.Cash.Proof.eps) qq124
                                 let qq132 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 446424999999⟩ RankCircuits.Cash.Proof.eps) qq124
                                 have qq133 := @RankCircuits.Cash.Proof.aj ℝ qq3 qq132 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have qq134 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq131 qq133
                                 have qq135 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node qq132 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 24670355908266, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                   (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have qq136 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq134 qq130 qq135
                                 have qq137 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq115 qq129 qq136
                                 have qq138 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨1, 0, 35713⟩) rfl
                                 have qq139 := @RankCircuits.Cash.Proof.epsL ℝ qq3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 have qq140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) qq139 rfl
                                 have qq141 := @RankCircuits.Cash.Proof.epsL ℝ qq3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 have qq142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨35714, 0, 0⟩) (⟨1, 0, 0⟩) (⟨35714, 0, 0⟩) qq141 rfl
                                 have qq143 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                                 have qq144 := @RankCircuits.Cash.Proof.azr ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨35714, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have qq145 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq143 qq144
                                 have qq146 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ qq29 qq25 qq31 qq27 qq140 qq142 qq145 (@Eq.refl Bool true)
                                 have qq147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨35714, 0, 0⟩) (⟨1, 0, 35713⟩) (⟨1, 0, 0⟩) qq122 rfl
                                 have qq148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 35713⟩) (⟨0, 124388, 17856⟩) qq106 rfl
                                 have qq149 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq147 qq148 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have qq150 := RankCircuits.Cash.L.posScaleD _ _ _ 1 qq138 qq149 (RankCircuits.Cash.L.packD _ _ qq146)
                                 have qq151 := @RankCircuits.Cash.L.unpackD ℝ qq3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 124388, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt qq150
                                 have qq152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) qq122 rfl
                                 have qq153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 124388, 17856⟩) (⟨2, 0, 0⟩) (⟨0, 248776, 17856⟩) qq106 rfl
                                 have qq154 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq152 qq153 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have qq155 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq151 qq31 qq154
                                 have qq156 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨1, 0, 1⟩) rfl
                                 have qq157 := @RankCircuits.Cash.L.linkAtom ℝ qq3 RankCircuits.Cash.L.Rules.realLaw qq17
                                 have qq158 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq68 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have qq159 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq68 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let qq160 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq17) 1 RankCircuits.Cash.Proof.eps
                                 let qq161 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq160
                                 have qq162 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq159 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq161)
                                 have qq163 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ qq24 qq157 qq20 qq158 qq162
                                 have qq164 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq160 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq165 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq159 qq164 qq51
                                 have qq166 := RankCircuits.Cash.L.negD _ _ 4 qq165 (RankCircuits.Cash.L.packD _ _ qq163)
                                 have qq167 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq68) rfl
                                 have qq168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq160) rfl
                                 let qq169 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq160
                                 have qq170 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq167 qq168 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq69 qq169)
                                 have qq171 := RankCircuits.Cash.L.posScaleD _ _ _ 4 qq156 qq170 qq166
                                 have qq172 := @RankCircuits.Cash.L.unpackD ℝ qq3 (RankCircuits.Cash.Proof.node qq69 qq169) RankCircuits.Cash.Proof.Kind.eq qq171
                                 have qq173 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq68) rfl
                                 have qq174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq160) rfl
                                 have qq175 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq68) qq161
                                 have qq176 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq173 qq174 qq175
                                 let qq178 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 8 RankCircuits.Cash.Proof.eps)
                                 let qq179 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq178) 1 RankCircuits.Cash.Proof.eps
                                 let qq180 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq179
                                 let qq181 := RankCircuits.Cash.Proof.pre e.s 2 RankCircuits.Cash.Proof.eps
                                 let qq182 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq181
                                 let qq183 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq182) 1 RankCircuits.Cash.Proof.eps
                                 let qq184 := RankCircuits.Cash.Proof.node qq180 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq183)
                                 have qq185 := @RankCircuits.Cash.L.linkAtom ℝ qq3 RankCircuits.Cash.L.Rules.realLaw qq178
                                 have qq186 := @RankCircuits.Cash.L.linkAtom ℝ qq3 RankCircuits.Cash.L.Rules.realLaw qq182
                                 have qq187 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq181 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have qq188 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq187 (@RankCircuits.Cash.Proof.azr ℝ qq3 qq178)
                                 have qq190 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 1 1 qq18) rfl
                                 have qq192 := fun (qq189 : RankCircuits.Cash.L.D qq182 6) => RankCircuits.Cash.L.Product.conflict _ _ _ qq190 1 1 _ (RankCircuits.Cash.L.packD _ _ qq80) (RankCircuits.Cash.L.packD _ _ qq80) qq189 rfl
                                 have qq193 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 e.s)
                                 have qq194 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq193 qq190
                                 have qq195 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 2 2 qq18) rfl
                                 have qq196 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq194 qq195
                                 have qq197 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 4 4 qq18) rfl
                                 have qq198 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq196 qq197
                                 have qq199 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq181 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq200 := RankCircuits.Cash.Proof.normNeg _ _ _ qq194 qq199
                                 have qq201 := @RankCircuits.Cash.Proof.aj ℝ qq3 qq178 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq181)
                                 have qq202 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq198 qq200 qq201
                                 have qq204 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq183 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 let qq205 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq183
                                 have qq206 := @RankCircuits.Cash.Proof.left1 ℝ _ qq180 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq183) qq205 RankCircuits.Cash.Proof.z qq180 qq204 (@RankCircuits.Cash.Proof.azr ℝ qq3 qq180)
                                 have qq210 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨1, 0, 5⟩) rfl
                                 have qq211 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 5⟩) (⟨1, 0, 5⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq179) (@Eq.refl Bool true)
                                 have qq212 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq183) rfl
                                 let qq213 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ qq179
                                 have qq214 := @RankCircuits.Cash.Proof.aj ℝ qq3 qq213 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ qq183)
                                 have qq215 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq211 qq212 qq214
                                 have qq217 := @RankCircuits.Cash.L.linkAtom ℝ qq3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 4 RankCircuits.Cash.Proof.eps))
                                 have qq218 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq183 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have qq219 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq183 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let qq220 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 4 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
                                 have qq221 := @RankCircuits.Cash.Proof.azl ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq220)
                                 have qq222 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq219 qq221
                                 have qq223 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ qq186 qq217 qq195 qq218 qq222
                                 have qq224 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq220 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq225 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq183) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq220) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq183)
                                   (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq220) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq219 qq224 qq51
                                 have qq226 := RankCircuits.Cash.L.negD _ _ 4 qq225 (RankCircuits.Cash.L.packD _ _ qq223)
                                 have qq227 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq183) rfl
                                 have qq228 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq220) (@Eq.refl Bool true)
                                 let qq229 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq220
                                 have qq230 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq227 qq228 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq205 qq229)
                                 have qq231 := RankCircuits.Cash.L.posScaleD _ _ _ 4 qq156 qq230 qq226
                                 have qq232 := @RankCircuits.Cash.L.unpackD ℝ qq3 (RankCircuits.Cash.Proof.node qq205 qq229) RankCircuits.Cash.Proof.Kind.eq qq231
                                 have qq233 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 2⟩) (⟨2, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq183) rfl
                                 have qq234 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 2⟩) (⟨0, 1, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq220) rfl
                                 let qq235 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 2⟩ qq220
                                 have qq236 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 2⟩ qq183) qq235
                                 have qq237 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq233 qq234 qq236
                                 have qq238 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq183 (⟨0, 1, 5⟩) (⟨2, 0, 2⟩) (⟨1, 0, 1⟩) rfl
                                 let qq239 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq183
                                 have qq240 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq238 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq213 qq239)
                                 let qq241 := RankCircuits.Cash.Proof.node qq213 qq239
                                 have qq242 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq240 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq241 qq235)
                                 have qq246 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq68 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                 have qq247 := @RankCircuits.Cash.Proof.azr ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 446424999999⟩ RankCircuits.Cash.Proof.eps)
                                 have qq248 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq246 qq247
                                 have qq249 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let qq250 := RankCircuits.Cash.Proof.node qq161 qq241
                                 have qq251 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq249 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq250)
                                 have qq252 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 446424999999⟩ RankCircuits.Cash.Proof.eps) qq250
                                 have qq253 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq248 qq251 qq252
                                 have qq254 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 24670355908266, 17856⟩) (⟨0, 248776, 17856⟩) (⟨0, 24670356157042, 17856⟩) rfl
                                 have qq255 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 24670356157042, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) qq235
                                 have qq256 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq254 qq255
                                 have qq257 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 446424999999⟩ RankCircuits.Cash.Proof.eps) qq250)
                                   (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 24670356157042, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) qq235)
                                 have qq258 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq253 qq256 qq257
                                 have qq260 := @RankCircuits.Cash.L.linkAtom ℝ qq3 RankCircuits.Cash.L.Rules.realLaw qq78
                                 let qq261 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg qq78) 1 RankCircuits.Cash.Proof.eps
                                 have qq262 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq261 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have qq263 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq261 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have qq264 := @RankCircuits.Cash.Proof.left1 ℝ _ qq205 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq261) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq261) RankCircuits.Cash.Proof.z qq205 qq263
                                   (@RankCircuits.Cash.Proof.azr ℝ qq3 qq205)
                                 have qq265 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ qq260 qq186 qq190 qq262 qq264
                                 have qq266 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ qq265)
                                 have qq267 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq183) rfl
                                 have qq268 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq261) (@Eq.refl Bool true)
                                 let qq269 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq183
                                 let qq270 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq261
                                 have qq271 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq267 qq268 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq269 qq270)
                                 have qq272 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨50000000, 0, 34657358⟩) rfl
                                 have qq273 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                 have qq274 := @RankCircuits.Cash.Proof.azl ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have qq275 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq273 qq274
                                 have qq276 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ qq29 qq275)
                                 have qq277 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq278 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq273 qq277 qq51
                                 have qq279 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) qq18 rfl
                                 have qq280 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) qq106 rfl
                                 have qq281 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq279 qq280 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have qq282 := RankCircuits.Cash.L.posScaleD _ _ _ 2 qq272 qq281 (RankCircuits.Cash.L.negD _ _ 1 qq278 qq276)
                                 have qq283 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                 have qq284 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq58 qq283 qq51
                                 have qq285 := @RankCircuits.Cash.L.unpackD ℝ qq3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                                   (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                                   (RankCircuits.Cash.L.negD _ _ _ qq284 qq282)
                                 have qq286 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨427504694996232486039, 0, 446424999999⟩) (⟨0, 427504694996232486039, 446424999999⟩) qq18 rfl
                                 have qq287 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨427504694996232486039, 0, 446424999999⟩) (⟨24670356157042, 0, 17856⟩) qq106 rfl
                                 have qq288 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq286 qq287 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have qq289 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq285 qq111 qq288
                                 have qq290 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ qq266 qq271) qq289 (@RankCircuits.Cash.Proof.both ℝ _ qq269 qq270 _ _ _ _ _
                                   (@RankCircuits.Cash.Proof.ajs ℝ _ qq269 _) (@RankCircuits.Cash.Proof.aj ℝ _ qq270 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                 let qq292 := RankCircuits.Cash.Proof.node qq161 (RankCircuits.Cash.Proof.node qq270 qq98)
                                 have qq293 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq160 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have qq294 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq261 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 let qq295 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq261
                                 have qq296 := @RankCircuits.Cash.Proof.left0 ℝ _ qq295 qq8 qq270 RankCircuits.Cash.Proof.z qq8 qq294 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq8)
                                 have qq297 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq293 qq296 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq8)
                                 have qq298 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ qq157 qq260 qq9 qq15 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq161 qq270) qq297
                                 have qq299 := @RankCircuits.Cash.L.weaken ℝ _ qq6 1 3 rfl (RankCircuits.Cash.L.refute _ _ qq82)
                                 have qq300 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq261 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq301 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have qq302 := @RankCircuits.Cash.Proof.both ℝ _ qq270 qq98 qq295 qq8 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq300 qq301 qq51
                                 let qq303 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq160
                                 have qq304 := @RankCircuits.Cash.Proof.both ℝ _ qq161 (RankCircuits.Cash.Proof.node qq270 qq98) qq303
                                   (RankCircuits.Cash.Proof.node qq295 qq8) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq164 qq302 qq51
                                 have qq306 := fun (qq291 : RankCircuits.Cash.L.D qq292 3) => RankCircuits.Cash.L.orClash _ _ _ _ qq298 qq299 (RankCircuits.Cash.L.negD _ _ _ qq304 qq291)
                                 have qq307 := @RankCircuits.Cash.L.unpackD ℝ qq3 qq292 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ qq306)
                                 have qq308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq160) rfl
                                 have qq309 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq261) rfl
                                 have qq310 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq7) rfl
                                 have qq311 := @RankCircuits.Cash.Proof.mulL ℝ _ qq270 qq98 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq295 qq8 (RankCircuits.Cash.Proof.node qq295 qq8) qq309 qq310
                                   (@RankCircuits.Cash.Proof.aj ℝ qq3 qq295 qq8)
                                 have qq312 := @RankCircuits.Cash.Proof.aj ℝ qq3 qq303 (RankCircuits.Cash.Proof.node qq295 qq8)
                                 have qq313 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq308 qq311 qq312
                                 have qq314 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq220 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have qq315 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq220 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have qq316 := @RankCircuits.Cash.Proof.left1 ℝ _ qq180 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq220) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq220) RankCircuits.Cash.Proof.z qq180 qq315
                                   (@RankCircuits.Cash.Proof.azr ℝ qq3 qq180)
                                 have qq317 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ qq217 qq185 qq197 qq314 qq316
                                 have qq318 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ qq317)
                                 have qq319 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 5⟩) (⟨0, 1, 5⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq179) rfl
                                 have qq320 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 5⟩) (⟨1, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq220) rfl
                                 let qq321 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ qq179
                                 let qq322 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 2⟩ qq220
                                 have qq323 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq319 qq320 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq321 qq322)
                                 have qq324 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ qq307 qq313) (RankCircuits.Cash.Proof.heqMul _ _ _ qq318 qq323)
                                   (@RankCircuits.Cash.Proof.both ℝ _ qq303 _ qq321 qq322 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ qq303 qq321) (@RankCircuits.Cash.Proof.left1 ℝ _ qq295 qq8 qq322 _ _
                                   (@RankCircuits.Cash.Proof.aj ℝ _ qq8 qq322) (@RankCircuits.Cash.Proof.aj ℝ _ qq295 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                 let qq325 := RankCircuits.Cash.Proof.node qq321 qq269
                                 have qq326 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq269 qq321) (@RankCircuits.Cash.Proof.aj ℝ qq3 qq303 qq325)
                                 let qq327 := RankCircuits.Cash.Proof.node qq303 qq325
                                 have qq328 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 446424999999⟩ RankCircuits.Cash.Proof.eps) qq327
                                 have qq329 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq326 qq328
                                 have qq330 := @RankCircuits.Cash.Proof.azl ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨24670356157042, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have qq331 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq300 qq330
                                 let qq332 := RankCircuits.Cash.Proof.node qq8 qq322
                                 have qq333 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨24670356157042, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) qq332
                                 have qq334 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq331 qq333
                                 have qq335 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 446424999999⟩ RankCircuits.Cash.Proof.eps) qq327)
                                   (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨24670356157042, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) qq332)
                                 have qq336 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq329 qq334 qq335
                                 have qq337 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ qq290 qq324 qq336
                                 have qq338 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 RankCircuits.Cash.Proof.eps (⟨427504694996232486039, 0, 446424999999⟩) (⟨0, 427504694996232486039, 446424999999⟩) rfl
                                 have qq339 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq179 (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
                                 have qq340 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq183 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                 have qq341 := @RankCircuits.Cash.Proof.both ℝ _ qq213 qq239 qq321 qq269 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq339 qq340 qq51
                                 have qq342 := @RankCircuits.Cash.Proof.both ℝ _ qq161 qq241 qq303 qq325 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq164 qq341 qq51
                                 have qq343 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 446424999999⟩ RankCircuits.Cash.Proof.eps) qq250 (RankCircuits.Cash.Proof.leaf
                                   ⟨0, 427504694996232486039, 446424999999⟩ RankCircuits.Cash.Proof.eps) qq327 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq338 qq342 qq51
                                 have qq344 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 24670356157042, 17856⟩) (⟨24670356157042, 0, 17856⟩) rfl
                                 have qq345 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq220 (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
                                 have qq346 := @RankCircuits.Cash.Proof.right1 ℝ _ qq8 qq322 qq235 RankCircuits.Cash.Proof.z qq8 qq345 (@RankCircuits.Cash.Proof.azr ℝ qq3 qq8)
                                 have qq347 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 24670356157042, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) qq235 (RankCircuits.Cash.Proof.leaf ⟨24670356157042, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                   (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) qq332 RankCircuits.Cash.Proof.z qq8 qq8 qq344 qq346 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq8)
                                 have qq348 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq343 qq347 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq8)
                                 have qq351 := fun (qq1 : (¬e.s ^ 8 ≤ e.s ^ 2 :)) => have qq203 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq202 (RankCircuits.Cash.Proof.negLE _ _ _ qq1) :); have qq208 := (fun
                                   (qq177 : RankCircuits.Cash.L.D qq184 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ qq185 qq186 qq188 qq206 _ _ 1 _ (@RankCircuits.Cash.L.topD ℝ qq3 qq178) (RankCircuits.Cash.L.refute _ _ qq192)
                                   (RankCircuits.Cash.L.packD _ _ qq203) qq177 (@Eq.refl Bool true) :); have qq209 := (@RankCircuits.Cash.L.unpackD ℝ qq3 qq184 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ qq208) :);
                                   have qq216 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq209 qq210 qq215 :); have qq243 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq216
                                   (RankCircuits.Cash.Proof.heqMul _ _ _ qq232 qq237) qq242 :); have qq244 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ qq172 qq176) qq243
                                   (@RankCircuits.Cash.Proof.right0 ℝ _ qq241 qq235 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ qq161 qq241 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ qq161 qq241) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                   (@RankCircuits.Cash.Proof.aj ℝ _ _ qq235)) :); have qq245 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq155 qq244
                                   (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ qq235 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                   (@RankCircuits.Cash.Proof.aj ℝ _ _ qq235) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                   have qq259 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq137 qq245 qq258 :);
                                   have qq349 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq259 qq337 qq348 :);
                                   have qq350 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq99 qq349 qq301 :); (RankCircuits.Cash.Proof.hfalse qq350 :)
                                 exact Classical.byContradiction qq351)
  exact ⟨by (set_option backward.isDefEq.respectTransparency false in
             have qq6 := fun (qq1 : (¬(1 - e.s ^ 2) * Env.delta e ≤ q none :)) => have qq2 : (0 : ℝ) < (Env.delta e) := ((Env.Valid.delta_pos v) :); have qq3 : ((q none) : ℝ) < ((1 - e.s ^ 2) * Env.delta e :) := ((not_le.mp qq1) :);
               have qq4 : (((1 - e.s ^ 8) * Env.delta e :) : ℝ) ≤ (q none) := (hl :); (lt_irrefl _ (by linear_combination (mul_nonneg (sub_nonneg.mpr hs) (le_of_lt (sub_pos.mpr qq2))) + qq3 + qq4 : (0 : ℝ) < 0) :)
             exact Classical.byContradiction qq6), by (set_option backward.isDefEq.respectTransparency false in
                                                       have qq6 := fun (qq1 : (¬q none ≤ (1 + e.s ^ 2) * Env.delta e :)) => have qq2 : ((q none) : ℝ) ≤ ((1 + e.s ^ 8) * Env.delta e :) := (hr :);
                                                         have qq3 : (((1 + e.s ^ 2) * Env.delta e :) : ℝ) < (q none) := ((not_le.mp qq1) :); have qq4 : (0 : ℝ) < (Env.delta e) := ((Env.Valid.delta_pos v) :);
                                                         (lt_irrefl _ (by linear_combination (mul_nonneg (le_of_lt (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (mul_self_nonneg (e.s ^ 4 :)))) (sub_nonneg.mpr qq2)) + (mul_pos
                                                                            (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (mul_self_nonneg (e.s ^ 4 :))) (sub_pos.mpr qq3)) + (mul_nonneg (sub_nonneg.mpr hs) (le_of_lt (mul_pos
                                                                            (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (mul_self_nonneg (e.s ^ 4 :))) (sub_pos.mpr qq4)))) : (0 : ℝ) < 0) :)
                                                       exact Classical.byContradiction qq6)⟩

/-- Group edge here forces common panel and repetition consistency. -/
private theorem cross {a b c : M.K} {i j d r i' u r' j' d'}
    (he : (M.grp h).E (M.gx h a i j d) (M.gy h b r i' u) (M.gz h c r' j' d')) :
    a = c ∧ b = c ∧ d = d' ∧
    ∃ x ∈ (M.A a).X i j, ∃ y ∈ (M.A b).Y r i' u, ∃ z ∈ (M.A c).Z r' j', (M.P c).edge x y z := by
  obtain ⟨x,hx⟩ := (M.valid a).x_nonempty v i j
  obtain ⟨y,hy⟩ := (M.valid b).y_nonempty v r i' u
  obtain ⟨z,hz⟩ := (M.valid c).z_nonempty v r' j'
  rw [← M.gx_eq h _ hx, ← M.gy_eq h hy, ← M.gz_eq h _ hz] at he
  obtain ⟨hd,he⟩ := (M.edge_iff h ..).mp ((Canon.valid _ _ _ _).mpr he)
  rw [M.out_iff_z ((M.valid c).inside_z _ _ hz)] at he
  exact ⟨M.split.x ((M.valid a).inside_x _ _ hx) ((M.good c).x he),
    M.split.y ((M.valid b).inside_y _ _ _ hy) ((M.good c).y he), hd,x,hx,y,hy,z,hz,he⟩

/-- Whole ACT certificate valid, including selection across blocks
(by panel scores on ballast). -/
theorem cert_valid (hf : Fits e S) (hh : ∀ d, |h d| ≤ 1)
    {N : ℝ} (hN : 1 ≤ N) (hcap : Nat.card U * N ≤ e.repeatCap) :
    (M.cert h).Valid N where
  range := M.range h v hf hh
  spec := valid_spec v
  grouping := Canon.valid _
  block k := M.block_valid h v hf hh hN hcap k.1 k.2
  chi := by
    rintro ⟨a,u⟩ ⟨b,u'⟩ ⟨c,t⟩ i j r i' r' j' he
    obtain ⟨rfl,rfl,_⟩ := M.cross h v he
    exact ⟨rfl,rfl⟩
  select := by
    rintro ⟨a,u⟩ ⟨b,u'⟩ ⟨c,t⟩ i j r i' r' j' he p hp q hq hz hs
    obtain ⟨ha,hb,hd,ht⟩ := M.cross h v he
    change a = c at ha
    change b = c at hb
    subst a b
    have hc := M.valid c
    have hx := (M.wide_x h v hp).core v (hc.gx v _)
    have hy := (M.thin h v hq).core v (hc.gy v _)
    have hz' := (M.wide_z h v hz).core v (hc.gz v _)
    obtain ⟨hi,hr,hj,hu'⟩ := hc.select ht _ _ hx hy hz' hs
    have hu : u = t := j.1.prop.symm.trans ((congrArg _ hj).trans j'.1.prop)
    have hu' : u = u' := j.1.prop.symm.trans hu'
    subst t u'
    exact ⟨rfl,rfl,heq_of_eq hi,heq_of_eq hr,heq_of_eq (Prod.ext (Subtype.ext hj) hd)⟩

end Pack
end OAI.NumberTheory.EllipticRank.Housing
