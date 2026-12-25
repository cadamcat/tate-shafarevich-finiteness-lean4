-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Gate.Cash.Pi

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Deck)
open Gems

variable {t : Theater} {r s : Shard}
variable {R : Inv.Roll}

namespace Receipt
open scoped BigOperators

variable {J : Type} [Fintype J]

/-- Supply class: binary grade costing asks only for flatness of near-optimizers
of lots from this class. -/
structure Series (P : Receipt t r R → Prop) : Prop where
  basic (a) : P a → a.src.vol ≤ t.I.H
  flat {J : Type} [Fintype J] (q : J → Receipt t r R)
    (len : Fintype.card J ≤ t.I.H) (good : ∀ j, P (q j))
    {s : Shard} (u : Shard.Lift r s) :
    ∀ x, (pi fun j => (q j).lift u).Near x → x.Flat

variable {P : Receipt t r R → Prop} (h : Series P) (C : t.Rolling)
variable (q : J → Receipt t r R)

include h in
lemma Series.small_lot (len : Fintype.card J ≤ t.I.H) (good : ∀ j, P (q j)) :
    (pi q).src.vol ≤ t.I.H ^ 2 := by
  rw [pi_vol]
  apply (Finset.sum_le_sum (fun j _ => h.basic (q j) (good j))).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,sq]
  exact mul_le_mul_of_nonneg_right len (by (set_option backward.isDefEq.respectTransparency false in
                                            let qq2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                            have qq3 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                              (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ qq2 t.n)
                                            have qq4 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (Inv.Scale.H t.I) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have qq5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 (Inv.Scale.H t.I)) qq4
                                            have qq6 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Inv.Scale.H t.I) 1 Cash.Proof.eps))
                                            have qq7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq2) qq5 qq6
                                            have qq9 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (Inv.Scale.H t.I) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have qq10 := And.right (And.right (And.right (Dial.pay t.toDial)))
                                            have qq11 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (Nat.cast t.n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have qq12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 (Nat.cast t.n)) qq11
                                            have qq13 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Inv.Scale.H t.I) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast t.n) 1 Cash.Proof.eps))
                                            have qq14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (Inv.Scale.H t.I)) qq12 qq13
                                            have qq15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq14 (And.left (And.right (And.right qq10)))
                                            have qq16 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (Nat.cast t.n) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have qq17 := Cash.Proof.both _ _ _ _ _ _ _ qq16 qq4 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                            have qq18 := @Cash.L.linkAtom ℝ qq2 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t.n) 1 Cash.Proof.eps))
                                            have qq19 := @Cash.L.linkAtom ℝ qq2 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Inv.Scale.H t.I) 1 Cash.Proof.eps))
                                            have qq20 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t.n) 1 Cash.Proof.eps))
                                            have qq21 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Inv.Scale.H t.I) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have qq22 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t.n) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                            have qq23 := @Cash.L.topD ℝ qq2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                              (Nat.cast t.n) 1 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                              (Inv.Scale.H t.I) 1 Cash.Proof.eps))) 1 Cash.Proof.eps)))
                                            have qq25 := fun (qq1 : ¬0 ≤ Inv.Scale.H t.I) => have qq8 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq7 (Cash.Proof.negLE _ _ _ qq1) :);
                                              (Cash.L.OrderBox.conflict _ _ _ _ _ _ qq18 qq19 (Cash.Proof.left1 _ _ _ _ _ qq9 qq20) (Cash.Proof.left1 _ _ _ _ _ qq21 qq22) 5 2 6 _ (Cash.L.packD _ _ qq3) (Cash.L.negD _ _ 1 qq9
                                                 (Cash.L.packD _ _ qq8)) (Cash.L.negD _ _ 5 qq17 (Cash.L.packD _ _ qq15)) qq23 (@Eq.refl Bool true) :)
                                            exact Classical.byContradiction qq25))

include C in
lemma champion_pi :
    ∃ (s : Shard) (u : Shard.Lift r s) (x : _),
      (pi fun j => (q j).lift u).Near x ∧
      (pi q).award ≤ (pi fun j => (q j).lift u).merit x + t.I.dust^64 := by
  obtain ⟨s,u,e⟩ := (pi q).champion C
  rw [pi_lift] at e
  exact ⟨s,u,e⟩

lemma len_sub (len : Fintype.card J ≤ t.I.H) (p : J → Prop) [DecidablePred p] :
    Fintype.card (Subtype p) ≤ t.I.H :=
  (Nat.cast_le.mpr (Fintype.card_subtype_le p)).trans len

include h C in
/-- Binary split: since bounding award, can choose a near
winner after shard lift, so flatness available. -/
lemma Series.binary (len : Fintype.card J ≤ t.I.H) (good : ∀ j, P (q j))
    (p : J → Prop) [DecidablePred p] :
    (pi q).award ≤ (pi fun j : Subtype p => q j.val).award +
      (pi fun j : {j // ¬p j} => q j.val).award + t.I.fee (pi q).src.vol / t.I.G := by
  obtain ⟨s,u,x,n,a⟩ := champion_pi C q
  let m j := (q j).lift u
  have small (w : J → Prop) [DecidablePred w] :
      (pi fun j : Subtype w => m j.val).src.vol ≤ t.I.H^2 :=
    h.small_lot (fun j => q j.val) (len_sub len w) (fun j => good j.val)
  have le (w : J → Prop) [DecidablePred w] :
      (pi fun j : Subtype w => m j.val).award ≤ (pi fun j : Subtype w => q j.val).award := by
    rw [← pi_lift (fun j : Subtype w => q j.val)]
    exact award_lift _ C _
  exact a.trans ((add_le_add_left ((pi m).merit_le_score x) _).trans
    (((compatible m p).split C (h.flat q len good u x n) (small _) (small _)).trans
      (add_le_add_left (add_le_add (le _) (le _)) _)))

include h C in
set_option maxHeartbeats 4000000 in
lemma Series.single [Subsingleton J] (good : ∀ j, P (q j)) (j : J) :
    (pi q).award ≤ (q j).award + t.I.fee (pi q).src.vol / t.I.G := by
  obtain ⟨s,u,x,_,a⟩ := champion_pi C q
  let m i := (q i).lift u
  have small : (m j).src.vol ≤ t.I.H^2 := (h.basic _ (good j)).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                          let qq2 := t.toDial
                                                                          let qq3 := qq2.I
                                                                          let qq4 := Inv.Scale.H qq3
                                                                          let qq5 := qq4 ^ 2
                                                                          let qq7 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                          let qq8 : ℝ := Nat.cast qq2.n
                                                                          let qq9 := Cash.Proof.pre qq8 1 Cash.Proof.eps
                                                                          let qq10 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq9
                                                                          let qq11 := Cash.Proof.pre (Cash.L.Lg qq10) 1 Cash.Proof.eps
                                                                          let qq12 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq11
                                                                          have qq13 := @Cash.Proof.cLeaf ℝ qq7 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          have qq14 := Cash.Proof.left0 _ _ _ _ _ qq13 (@Cash.Proof.azl ℝ qq7 qq10)
                                                                          have qq15 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 0⟩) rfl)
                                                                          let qq17 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq9
                                                                          have qq19 := @Cash.Proof.cLeaf ℝ qq7 qq9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have qq20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq8) qq19
                                                                          have qq21 := @Cash.Proof.normSub ℝ _ 0 qq8 Cash.Proof.z qq17 qq17 (@Cash.Proof.normZero ℝ qq7) qq20 (@Cash.Proof.azl ℝ qq7 qq17)
                                                                          let qq25 : ℝ := Nat.cast qq2.N
                                                                          let qq26 := Cash.Proof.pre qq25 10000 Cash.Proof.eps
                                                                          let qq27 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq26
                                                                          let qq45 := Cash.Proof.pre qq25 1 Cash.Proof.eps
                                                                          let qq46 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq45
                                                                          let qq48 : ℝ := Nat.cast qq3.G
                                                                          let qq49 := Cash.Proof.pre qq48 10000 Cash.Proof.eps
                                                                          let qq50 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq49
                                                                          let qq68 := Cash.Proof.pre qq48 1 Cash.Proof.eps
                                                                          let qq69 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq68
                                                                          let qq71 := qq3.L
                                                                          let qq72 := Cash.Proof.pre qq71 32 Cash.Proof.eps
                                                                          let qq73 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq72
                                                                          let qq79 := Cash.Proof.pre qq71 1 Cash.Proof.eps
                                                                          let qq80 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq79
                                                                          have qq81 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                                          have qq82 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
                                                                          have qq83 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                          have qq84 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.hpos ℝ _ _ rfl)
                                                                            (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) qq81 (@Cash.Proof.hpos ℝ qq7
                                                                            (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq7 (⟨2, 0, 0⟩) rfl) qq82 qq83
                                                                          have qq85 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
                                                                          have qq86 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                                                          have qq87 := Cash.L.assemble _ _ _ _ _ _ qq84 qq84 (@Cash.Proof.hpos ℝ qq7 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq7 (⟨8, 0, 0⟩) rfl) qq85 qq86
                                                                          have qq88 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
                                                                          have qq89 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
                                                                          have qq90 := Cash.L.assemble _ _ _ _ _ _ qq87 qq88 (@Cash.Proof.hpos ℝ qq7 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq7 (⟨15625, 0, 0⟩) rfl) qq89
                                                                            (@Cash.Proof.ajs ℝ _ _ _)
                                                                          have qq91 := @Cash.Proof.cLeaf ℝ qq7 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                                                          have qq92 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq80 (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z qq80 qq91
                                                                            (@Cash.Proof.azl ℝ qq7 qq80)
                                                                          have qq93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
                                                                          have qq94 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq7 (⟨1000000, 0, 0⟩) rfl) qq93 qq15
                                                                          have qq95 := @Cash.Proof.cLeaf ℝ qq7 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                                                          have qq96 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq7 1000000) qq95
                                                                          have qq97 := @Cash.Proof.ajs ℝ qq7 qq80 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps)
                                                                          have qq98 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq71) qq96 qq97
                                                                          have qq99 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq98 (And.left (Dial.pay qq2))
                                                                          have qq100 := @Cash.Proof.cLeaf ℝ qq7 qq79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have qq101 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq80 (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                                            ⟨0, 1, 0⟩ qq79) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq91 qq100 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                                          have qq102 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
                                                                          have qq103 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR ℝ qq7 qq79) (@Eq.refl Bool true)
                                                                          let qq104 := Cash.Proof.leaf ⟨0, 1, 999999⟩ qq79
                                                                          have qq105 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq104
                                                                          have qq106 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq102 qq103 qq105) (Cash.L.negD _ _ 5 qq101
                                                                            (Cash.L.packD _ _ qq99))
                                                                          have qq107 := @Cash.Proof.cLeaf ℝ qq7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have qq108 := @Cash.Proof.cLeaf ℝ qq7 qq79 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                                                          let qq109 := Cash.Proof.leaf ⟨1, 0, 999999⟩ qq79
                                                                          have qq110 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq104 (Cash.Proof.leaf
                                                                            ⟨0, 1, 0⟩ Cash.Proof.eps) qq109 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq107 qq108 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                                          have qq111 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
                                                                          have qq112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq79) rfl
                                                                          have qq113 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq80
                                                                          have qq114 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq109 (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                                            ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq80 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq80) qq111 qq112 qq113
                                                                          have qq115 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ qq7 (⟨1000000, 0, 0⟩) rfl) qq114 (Cash.L.negD _ _ _ qq110 qq106)
                                                                          have qq116 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                                                          have qq117 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          let qq118 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps)
                                                                          have qq119 := Cash.Proof.left1 _ _ _ _ _ qq117 (@Cash.Proof.azr ℝ qq7 qq118)
                                                                          have qq120 := Cash.Proof.both _ _ _ _ _ _ _ qq119 qq116 (@Cash.Proof.azr ℝ qq7 qq118)
                                                                          have qq121 := @Cash.L.topD ℝ qq7 (Cash.Proof.node (Cash.Proof.node qq118 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                            ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                            ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                                          have qq123 := fun (qq78 : Cash.L.D qq80 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                                            (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq80) qq90 qq92 qq120 _ _ _ _ qq78 qq94 qq115 qq121 (@Eq.refl Bool true)
                                                                          have qq125 := fun (qq77 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq71 2 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq71 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq123)
                                                                            (Cash.L.refute _ _ qq123) qq77 rfl
                                                                          have qq127 := fun (qq76 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq71 4 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq71 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq125)
                                                                            (Cash.L.refute _ _ qq125) qq76 rfl
                                                                          have qq129 := fun (qq75 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq71 8 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq71 _ _ _ 4 4 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq127)
                                                                            (Cash.L.refute _ _ qq127) qq75 rfl
                                                                          have qq131 := fun (qq74 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq71 16 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq71 _ _ _ 8 8 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq129)
                                                                            (Cash.L.refute _ _ qq129) qq74 rfl
                                                                          have qq133 := fun (qq70 : Cash.L.D qq73 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ qq72 _ _ _ (@Cash.Proof.preB ℝ _ qq71 _ _ _ 16 16
                                                                            (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq131) (Cash.L.refute _ _ qq131) qq70 rfl
                                                                          have qq134 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq7 qq71)
                                                                          have qq135 := Cash.Proof.preB qq71 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq135 rfl
                                                                          have qq137 := Cash.Proof.preB qq71 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq138 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq137 rfl
                                                                          have qq139 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq134 qq136) qq138
                                                                          have qq140 := Cash.Proof.preB qq71 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq140 rfl
                                                                          have qq142 := Cash.Proof.preB qq71 _ _ _ 8 8 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq143 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq142 rfl
                                                                          have qq144 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq139 qq141) qq143
                                                                          have qq145 := Cash.Proof.preB qq71 _ _ _ 16 16 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq146 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq145 rfl
                                                                          have qq147 := @Cash.Proof.cLeaf ℝ qq7 qq72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          let qq148 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq72
                                                                          have qq149 := @Cash.Proof.normNeg ℝ _ (qq71 ^ 32) qq73 qq148 (Cash.Proof.powDouble _ _ _ _ qq144 qq146) qq147
                                                                          have qq150 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq48) qq149 (@Cash.Proof.ajs ℝ qq7 qq69 qq148)
                                                                          have qq151 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq150 (And.left (And.right (Dial.pay qq2)))
                                                                          have qq152 := @Cash.Proof.cLeaf ℝ qq7 qq72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          have qq153 := @Cash.Proof.cLeaf ℝ qq7 qq68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          let qq154 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq68
                                                                          have qq155 := @Cash.Proof.both ℝ _ qq148 qq69 qq73 qq154 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq152 qq153 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                                          have qq156 := @Cash.Proof.cLeaf ℝ qq7 qq68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          have qq157 := @Cash.Proof.both ℝ _ qq73 qq154 qq148 qq69 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq147 qq156 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                                          have qq158 := Cash.L.negD _ _ 6 qq157 (Cash.L.negD _ _ 5 qq155 (Cash.L.packD _ _ qq151))
                                                                          have qq159 := @Cash.Proof.left0 ℝ _ qq148 qq69 qq73 Cash.Proof.z qq69 qq152 (@Cash.Proof.azl ℝ qq7 qq69)
                                                                          let qq160 := Cash.Proof.pre (Cash.L.Lg qq73) 1 Cash.Proof.eps
                                                                          have qq161 := @Cash.Proof.cLeaf ℝ qq7 qq160 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          let qq162 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq69) 1 Cash.Proof.eps)
                                                                          have qq163 := Cash.Proof.left1 _ _ _ _ _ qq161 (@Cash.Proof.azr ℝ qq7 qq162)
                                                                          have qq164 := @Cash.L.topD ℝ qq7 (Cash.Proof.node qq162 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq160))
                                                                          have qq166 := fun (qq67 : Cash.L.D qq69 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq69)
                                                                            (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq73) qq159 qq163 _ _ 5 _ qq67 (Cash.L.refute _ _ qq133) qq158 qq164 (@Eq.refl Bool true)
                                                                          have qq168 := fun (qq66 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 2 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq48 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq166)
                                                                            (Cash.L.refute _ _ qq166) qq66 rfl
                                                                          have qq170 := fun (qq65 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 4 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq48 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq168)
                                                                            (Cash.L.refute _ _ qq168) qq65 rfl
                                                                          have qq172 := fun (qq64 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 8 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq48 _ _ _ 4 4 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq170)
                                                                            (Cash.L.refute _ _ qq170) qq64 rfl
                                                                          have qq174 := fun (qq63 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 9 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq48 _ _ _ 8 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq172)
                                                                            (Cash.L.refute _ _ qq166) qq63 rfl
                                                                          have qq176 := fun (qq62 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 18 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq48 _ _ _ 9 9 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq174)
                                                                            (Cash.L.refute _ _ qq174) qq62 rfl
                                                                          have qq178 := fun (qq61 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 19 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq48 _ _ _ 18 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq176)
                                                                            (Cash.L.refute _ _ qq166) qq61 rfl
                                                                          have qq180 := fun (qq60 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 38 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq48 _ _ _ 19 19 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq178)
                                                                            (Cash.L.refute _ _ qq178) qq60 rfl
                                                                          have qq182 := fun (qq59 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 39 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq48 _ _ _ 38 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq180)
                                                                            (Cash.L.refute _ _ qq166) qq59 rfl
                                                                          have qq184 := fun (qq58 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 78 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq48 _ _ _ 39 39 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq182)
                                                                            (Cash.L.refute _ _ qq182) qq58 rfl
                                                                          have qq186 := fun (qq57 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 156 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq48 _ _ _ 78 78 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq184)
                                                                            (Cash.L.refute _ _ qq184) qq57 rfl
                                                                          have qq188 := fun (qq56 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 312 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq48 _ _ _ 156 156 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq186)
                                                                            (Cash.L.refute _ _ qq186) qq56 rfl
                                                                          have qq190 := fun (qq55 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 624 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq48 _ _ _ 312 312 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq188)
                                                                            (Cash.L.refute _ _ qq188) qq55 rfl
                                                                          have qq192 := fun (qq54 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 625 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq48 _ _ _ 624 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq190)
                                                                            (Cash.L.refute _ _ qq166) qq54 rfl
                                                                          have qq194 := fun (qq53 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 1250 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq48 _ _ _ 625 625 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq192)
                                                                            (Cash.L.refute _ _ qq192) qq53 rfl
                                                                          have qq196 := fun (qq52 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 2500 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq48 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq194)
                                                                            (Cash.L.refute _ _ qq194) qq52 rfl
                                                                          have qq198 := fun (qq51 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 5000 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq48 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq196)
                                                                            (Cash.L.refute _ _ qq196) qq51 rfl
                                                                          have qq200 := fun (qq47 : Cash.L.D qq50 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ qq49 _ _ _ (@Cash.Proof.preB ℝ _ qq48 _ _ _ 5000 5000
                                                                            (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq198) (Cash.L.refute _ _ qq198) qq47 rfl
                                                                          have qq201 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq7 qq48)
                                                                          have qq202 := Cash.Proof.preB qq48 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq203 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq202 rfl
                                                                          have qq204 := Cash.Proof.preB qq48 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq205 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq204 rfl
                                                                          have qq206 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq201 qq203) qq205
                                                                          have qq207 := Cash.Proof.preB qq48 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq208 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq207 rfl
                                                                          have qq209 := Cash.Proof.preB qq48 _ _ _ 8 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq210 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq209 rfl
                                                                          have qq211 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq206 qq208) (@Cash.Proof.normAtom ℝ qq7 qq48) qq210
                                                                          have qq212 := Cash.Proof.preB qq48 _ _ _ 9 9 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq213 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq212 rfl
                                                                          have qq214 := Cash.Proof.preB qq48 _ _ _ 18 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq215 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq214 rfl
                                                                          have qq216 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq211 qq213) (@Cash.Proof.normAtom ℝ qq7 qq48) qq215
                                                                          have qq217 := Cash.Proof.preB qq48 _ _ _ 19 19 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq218 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq217 rfl
                                                                          have qq219 := Cash.Proof.preB qq48 _ _ _ 38 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq220 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq219 rfl
                                                                          have qq221 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq216 qq218) (@Cash.Proof.normAtom ℝ qq7 qq48) qq220
                                                                          have qq222 := Cash.Proof.preB qq48 _ _ _ 39 39 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq223 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq222 rfl
                                                                          have qq224 := Cash.Proof.preB qq48 _ _ _ 78 78 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq225 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq224 rfl
                                                                          have qq226 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq221 qq223) qq225
                                                                          have qq227 := Cash.Proof.preB qq48 _ _ _ 156 156 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq228 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq227 rfl
                                                                          have qq229 := Cash.Proof.preB qq48 _ _ _ 312 312 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq230 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq229 rfl
                                                                          have qq231 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq226 qq228) qq230
                                                                          have qq232 := Cash.Proof.preB qq48 _ _ _ 624 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq233 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq232 rfl
                                                                          have qq234 := Cash.Proof.powSucc _ _ _ _ _ qq231 (@Cash.Proof.normAtom ℝ qq7 qq48) qq233
                                                                          have qq235 := Cash.Proof.preB qq48 _ _ _ 625 625 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq236 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq235 rfl
                                                                          have qq237 := Cash.Proof.preB qq48 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq238 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq237 rfl
                                                                          have qq239 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq234 qq236) qq238
                                                                          have qq240 := Cash.Proof.preB qq48 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq241 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq240 rfl
                                                                          have qq242 := Cash.Proof.preB qq48 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq243 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq242 rfl
                                                                          have qq244 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq239 qq241) qq243
                                                                          have qq245 := @Cash.Proof.cLeaf ℝ qq7 qq49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          let qq246 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq49
                                                                          have qq247 := @Cash.Proof.normNeg ℝ _ (qq48 ^ 10000) qq50 qq246 qq244 qq245
                                                                          have qq248 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq25) qq247 (@Cash.Proof.ajs ℝ qq7 qq46 qq246)
                                                                          have qq249 := And.left (And.right (And.right (And.right (Dial.pay qq2))))
                                                                          have qq250 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq248 qq249
                                                                          have qq251 := @Cash.Proof.cLeaf ℝ qq7 qq49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          have qq252 := @Cash.Proof.cLeaf ℝ qq7 qq45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          let qq253 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq45
                                                                          have qq254 := @Cash.Proof.both ℝ _ qq246 qq46 qq50 qq253 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq251 qq252 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                                          have qq255 := @Cash.Proof.cLeaf ℝ qq7 qq45 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          have qq256 := @Cash.Proof.both ℝ _ qq50 qq253 qq246 qq46 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq245 qq255 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                                          have qq257 := Cash.L.negD _ _ 6 qq256 (Cash.L.negD _ _ 5 qq254 (Cash.L.packD _ _ qq250))
                                                                          have qq258 := @Cash.Proof.left0 ℝ _ qq246 qq46 qq50 Cash.Proof.z qq46 qq251 (@Cash.Proof.azl ℝ qq7 qq46)
                                                                          let qq259 := Cash.Proof.pre (Cash.L.Lg qq50) 1 Cash.Proof.eps
                                                                          have qq260 := @Cash.Proof.cLeaf ℝ qq7 qq259 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          let qq261 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq46) 1 Cash.Proof.eps)
                                                                          have qq262 := Cash.Proof.left1 _ _ _ _ _ qq260 (@Cash.Proof.azr ℝ qq7 qq261)
                                                                          have qq263 := @Cash.L.topD ℝ qq7 (Cash.Proof.node qq261 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq259))
                                                                          have qq265 := fun (qq44 : Cash.L.D qq46 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq46)
                                                                            (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq50) qq258 qq262 _ _ 5 _ qq44 (Cash.L.refute _ _ qq200) qq257 qq263 (@Eq.refl Bool true)
                                                                          have qq267 := fun (qq43 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 2 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq265)
                                                                            (Cash.L.refute _ _ qq265) qq43 rfl
                                                                          have qq269 := fun (qq42 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 4 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq267)
                                                                            (Cash.L.refute _ _ qq267) qq42 rfl
                                                                          have qq271 := fun (qq41 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 8 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 4 4 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq269)
                                                                            (Cash.L.refute _ _ qq269) qq41 rfl
                                                                          have qq273 := fun (qq40 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 9 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 8 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq271)
                                                                            (Cash.L.refute _ _ qq265) qq40 rfl
                                                                          have qq275 := fun (qq39 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 18 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 9 9 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq273)
                                                                            (Cash.L.refute _ _ qq273) qq39 rfl
                                                                          have qq277 := fun (qq38 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 19 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 18 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq275)
                                                                            (Cash.L.refute _ _ qq265) qq38 rfl
                                                                          have qq279 := fun (qq37 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 38 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 19 19 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq277)
                                                                            (Cash.L.refute _ _ qq277) qq37 rfl
                                                                          have qq281 := fun (qq36 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 39 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 38 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq279)
                                                                            (Cash.L.refute _ _ qq265) qq36 rfl
                                                                          have qq283 := fun (qq35 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 78 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 39 39 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq281)
                                                                            (Cash.L.refute _ _ qq281) qq35 rfl
                                                                          have qq285 := fun (qq34 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 156 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 78 78 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq283)
                                                                            (Cash.L.refute _ _ qq283) qq34 rfl
                                                                          have qq287 := fun (qq33 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 312 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 156 156 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq285)
                                                                            (Cash.L.refute _ _ qq285) qq33 rfl
                                                                          have qq289 := fun (qq32 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 624 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 312 312 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq287)
                                                                            (Cash.L.refute _ _ qq287) qq32 rfl
                                                                          have qq291 := fun (qq31 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 625 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 624 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq289)
                                                                            (Cash.L.refute _ _ qq265) qq31 rfl
                                                                          have qq293 := fun (qq30 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 1250 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 625 625 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq291)
                                                                            (Cash.L.refute _ _ qq291) qq30 rfl
                                                                          have qq295 := fun (qq29 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 2500 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq293)
                                                                            (Cash.L.refute _ _ qq293) qq29 rfl
                                                                          have qq297 := fun (qq28 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 5000 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                            (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq295)
                                                                            (Cash.L.refute _ _ qq295) qq28 rfl
                                                                          have qq299 := fun (qq24 : Cash.L.D qq27 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ qq26 _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 5000 5000
                                                                            (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq297) (Cash.L.refute _ _ qq297) qq24 rfl
                                                                          have qq300 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq7 qq25)
                                                                          have qq301 := Cash.Proof.preB qq25 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq302 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq301 rfl
                                                                          have qq303 := Cash.Proof.preB qq25 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq304 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq303 rfl
                                                                          have qq305 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq300 qq302) qq304
                                                                          have qq306 := Cash.Proof.preB qq25 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq307 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq306 rfl
                                                                          have qq308 := Cash.Proof.preB qq25 _ _ _ 8 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq309 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq308 rfl
                                                                          have qq310 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq305 qq307) (@Cash.Proof.normAtom ℝ qq7 qq25) qq309
                                                                          have qq311 := Cash.Proof.preB qq25 _ _ _ 9 9 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq312 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq311 rfl
                                                                          have qq313 := Cash.Proof.preB qq25 _ _ _ 18 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq314 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq313 rfl
                                                                          have qq315 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq310 qq312) (@Cash.Proof.normAtom ℝ qq7 qq25) qq314
                                                                          have qq316 := Cash.Proof.preB qq25 _ _ _ 19 19 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq317 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq316 rfl
                                                                          have qq318 := Cash.Proof.preB qq25 _ _ _ 38 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq319 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq318 rfl
                                                                          have qq320 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq315 qq317) (@Cash.Proof.normAtom ℝ qq7 qq25) qq319
                                                                          have qq321 := Cash.Proof.preB qq25 _ _ _ 39 39 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq322 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq321 rfl
                                                                          have qq323 := Cash.Proof.preB qq25 _ _ _ 78 78 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq324 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq323 rfl
                                                                          have qq325 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq320 qq322) qq324
                                                                          have qq326 := Cash.Proof.preB qq25 _ _ _ 156 156 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq327 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq326 rfl
                                                                          have qq328 := Cash.Proof.preB qq25 _ _ _ 312 312 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq329 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq328 rfl
                                                                          have qq330 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq325 qq327) qq329
                                                                          have qq331 := Cash.Proof.preB qq25 _ _ _ 624 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq332 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq331 rfl
                                                                          have qq333 := Cash.Proof.powSucc _ _ _ _ _ qq330 (@Cash.Proof.normAtom ℝ qq7 qq25) qq332
                                                                          have qq334 := Cash.Proof.preB qq25 _ _ _ 625 625 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq335 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq334 rfl
                                                                          have qq336 := Cash.Proof.preB qq25 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq337 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq336 rfl
                                                                          have qq338 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq333 qq335) qq337
                                                                          have qq339 := Cash.Proof.preB qq25 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq340 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq339 rfl
                                                                          have qq341 := Cash.Proof.preB qq25 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq342 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq341 rfl
                                                                          have qq343 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq338 qq340) qq342
                                                                          have qq344 := @Cash.Proof.cLeaf ℝ qq7 qq26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          let qq345 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq26
                                                                          have qq346 := @Cash.Proof.normNeg ℝ _ (qq25 ^ 10000) qq27 qq345 qq343 qq344
                                                                          have qq347 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq8) qq346 (@Cash.Proof.ajs ℝ qq7 qq10 qq345)
                                                                          have qq348 := And.right (And.right (And.right (And.right (Dial.pay qq2))))
                                                                          have qq349 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq347 (And.left qq348)
                                                                          have qq350 := @Cash.Proof.cLeaf ℝ qq7 qq26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          have qq351 := @Cash.Proof.both ℝ _ qq345 qq10 qq27 qq17 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq350 qq19 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                                          have qq352 := @Cash.Proof.cLeaf ℝ qq7 qq9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          have qq353 := Cash.Proof.both _ _ _ _ _ _ _ qq344 qq352 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                                          have qq354 := Cash.L.negD _ _ 6 qq353 (Cash.L.negD _ _ 5 qq351 (Cash.L.packD _ _ qq349))
                                                                          have qq355 := Cash.Proof.left0 _ _ _ _ _ qq350 (@Cash.Proof.azl ℝ qq7 qq10)
                                                                          let qq356 := Cash.Proof.pre (Cash.L.Lg qq27) 1 Cash.Proof.eps
                                                                          have qq357 := @Cash.Proof.cLeaf ℝ qq7 qq356 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          have qq358 := Cash.Proof.left0 _ _ _ _ _ qq357 (@Cash.Proof.azl ℝ qq7 qq12)
                                                                          have qq359 := @Cash.Proof.cLeaf ℝ qq7 qq356 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have qq360 := @Cash.Proof.cLeaf ℝ qq7 qq11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          let qq361 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq356
                                                                          let qq362 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq11
                                                                          have qq363 := @Cash.Proof.both ℝ _ qq361 qq362 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq356) qq12 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq359 qq360
                                                                            (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                                          have qq364 := Cash.L.negD _ _ _ qq363 (@Cash.L.topD ℝ qq7 (Cash.Proof.node qq361 qq362))
                                                                          have qq366 := fun (qq23 : Cash.L.D qq10 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq10)
                                                                            (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq27) qq355 qq358 _ _ 5 7 qq23 (Cash.L.refute _ _ qq299) qq354 qq364 (@Eq.refl Bool true)
                                                                          have qq367 := @Cash.L.weaken ℝ _ qq10 1 3 rfl (Cash.L.refute _ _ qq366)
                                                                          have qq369 := fun (qq18 : qq8 = 0) => have qq22 := (@Cash.Proof.certify ℝ _ Cash.Proof.Kind.eq qq8 0 qq17 qq21 qq18 :); have qq368 := (Cash.L.intersect _ 4 3
                                                                            (Cash.L.packD _ _ qq22) (Cash.L.negD _ _ _ qq19 qq367) :); (Cash.L.botD _ qq368 :)
                                                                          have qq374 := fun (qq16 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq17) 1) => have qq373 := (fun (qq370 : 1 ≤ qq8) =>
                                                                            have qq371 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq8 _ qq10 _ _ (@Cash.Proof.normAtom ℝ qq7 qq8) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                            (@Cash.Proof.normOne ℝ _) qq107) (@Cash.Proof.ajs ℝ _ qq10 _)) qq370 :); have qq372 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ qq371) (@Cash.L.negD ℝ _ _ _ 1
                                                                            (@Cash.Proof.both ℝ _ _ qq17 _ qq10 _ _ _ qq107 qq352 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) qq16) :); (Cash.L.botD _ qq372 :) :);
                                                                            (Or.elim (Cash.L.Rules.natGap qq2.n) qq369 qq373 :)
                                                                          have qq375 := Cash.Proof.both _ _ _ _ _ _ _ qq107 qq352 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                                          have qq376 := Cash.L.negD _ _ _ qq375 (Cash.L.refute _ _ qq374)
                                                                          have qq378 := fun (qq6 : Cash.L.D qq12 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq10)
                                                                            (@Cash.L.linkOne ℝ qq7 Cash.L.Rules.realLaw) qq14 (@Cash.Proof.azr ℝ qq7 qq12) _ 1 5 _ (@Cash.L.topD ℝ qq7 qq10) qq15 qq376 qq6 rfl
                                                                          have qq379 := @Cash.L.unpackD ℝ qq7 qq12 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq378)
                                                                          let qq381 := Cash.Proof.pre qq4 2 Cash.Proof.eps
                                                                          let qq382 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq381
                                                                          let qq383 := Cash.Proof.pre (Cash.L.Lg qq382) 1 Cash.Proof.eps
                                                                          let qq384 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq383
                                                                          let qq385 := Cash.Proof.pre qq4 1 Cash.Proof.eps
                                                                          let qq386 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq385
                                                                          let qq387 := Cash.Proof.pre (Cash.L.Lg qq386) 1 Cash.Proof.eps
                                                                          let qq388 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq387
                                                                          let qq389 := Cash.Proof.node qq384 qq388
                                                                          have qq390 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq382
                                                                          have qq391 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq386
                                                                          have qq393 := Cash.Proof.preB qq4 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
                                                                          have qq394 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq393 rfl
                                                                          have qq396 := Cash.L.packD _ _ (@Cash.Proof.hsq ℝ _ qq386 qq382 qq394)
                                                                          have qq397 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq7 qq4)
                                                                          have qq398 := @Cash.Proof.cLeaf ℝ qq7 qq381 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          let qq399 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq381
                                                                          have qq400 := @Cash.Proof.normNeg ℝ _ qq5 qq382 qq399 (Cash.Proof.powDouble _ _ _ _ qq397 qq394) qq398
                                                                          have qq401 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq4) qq400 (@Cash.Proof.ajs ℝ qq7 qq386 qq399)
                                                                          have qq403 := @Cash.Proof.cLeaf ℝ qq7 qq381 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          have qq404 := @Cash.Proof.cLeaf ℝ qq7 qq385 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          let qq405 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq385
                                                                          have qq406 := @Cash.Proof.both ℝ _ qq399 qq386 qq382 qq405 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq403 qq404 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                                          have qq407 := @Cash.Proof.cLeaf ℝ qq7 qq385 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          have qq408 := @Cash.Proof.left1 ℝ _ qq382 qq405 qq386 Cash.Proof.z qq382 qq407 (@Cash.Proof.azr ℝ qq7 qq382)
                                                                          have qq409 := @Cash.Proof.cLeaf ℝ qq7 qq387 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          let qq410 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq387
                                                                          have qq411 := @Cash.Proof.left1 ℝ _ qq384 qq388 qq410 Cash.Proof.z qq384 qq409 (@Cash.Proof.azr ℝ qq7 qq384)
                                                                          have qq418 := @Cash.Proof.cLeaf ℝ qq7 qq383 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have qq419 := Cash.Proof.both _ _ _ _ _ _ _ qq418 qq409 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                                          have qq422 := @Cash.Proof.cLeaf ℝ qq7 qq11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have qq423 := Cash.Proof.both _ _ _ _ _ _ _ qq422 qq409 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                                          let qq425 := Cash.Proof.node qq12 qq388
                                                                          have qq426 := Cash.Proof.left1 _ _ _ _ _ qq407 (@Cash.Proof.azr ℝ qq7 qq10)
                                                                          have qq427 := Cash.Proof.left1 _ _ _ _ _ qq409 (@Cash.Proof.azr ℝ qq7 qq12)
                                                                          have qq428 := Cash.Proof.both _ _ _ _ _ _ _ qq352 qq404 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                                          have qq429 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq4 qq8 qq386 qq17 _ (@Cash.Proof.normAtom ℝ qq7 qq4) qq20
                                                                            (@Cash.Proof.ajs ℝ _ qq386 qq17)) (And.left (And.right qq348))
                                                                          have qq431 := fun (qq424 : Cash.L.D qq425 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq10) qq391 qq426 qq427 _ _ 6 _
                                                                            (Cash.L.refute _ _ qq366) (@Cash.L.topD ℝ qq7 qq386) (Cash.L.negD _ _ 5 qq428 (Cash.L.packD _ _ qq429)) qq424 rfl
                                                                          let qq432 := Cash.Proof.node qq362 qq410
                                                                          have qq433 := @Cash.L.negD ℝ _ qq425 qq432 6 qq423 (Cash.L.refute _ _ qq431)
                                                                          have qq434 := @Cash.L.unpackD ℝ qq7 qq432 Cash.Proof.Kind.ge qq433
                                                                          have qq435 := @Cash.Proof.aLeaf ℝ qq7 qq387 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                          have qq436 := @Cash.Proof.cLeaf ℝ qq7 qq387 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                          have qq437 := Cash.Proof.left1 _ _ _ _ _ qq436 (@Cash.Proof.azr ℝ qq7 qq384)
                                                                          have qq438 := Cash.L.sqLinked _ _ _ _ _ _ qq391 qq390 qq394 qq435 qq437
                                                                          have qq439 := Cash.Proof.hadd _ _ _ _ _ qq434 (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq438)) (@Cash.Proof.right1 ℝ _ qq384 _ qq432 _ _
                                                                            (@Cash.Proof.left1 ℝ _ qq362 qq410 _ qq388 _ (@Cash.Proof.aLeaf ℝ _ qq387 _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.aj ℝ _ qq362 qq388))
                                                                            (@Cash.Proof.aj ℝ _ qq384 _))
                                                                          have qq442 := fun (qq1 : ¬qq4 ≤ qq5) => have qq402 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq401 (Cash.Proof.negLE _ _ _ qq1) :); have qq413 := (fun
                                                                            (qq395 : Cash.L.D qq386 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq390 qq391 qq408 qq411 5 _ 2 _ qq396 qq395 (Cash.L.negD _ _ 1 qq406 (Cash.L.packD _ _ qq402))
                                                                            (@Cash.L.topD ℝ qq7 qq389) (@Eq.refl Bool true) :); have qq415 := (fun (qq392 : Cash.L.D qq382 6) => Cash.L.Product.conflict _ _ _ qq394 _ _ _
                                                                            (Cash.L.refute _ _ qq413) (Cash.L.refute _ _ qq413) qq392 (@Eq.refl Bool true) :); have qq417 := (fun (qq380 : Cash.L.D qq389 5) =>
                                                                            Cash.L.OrderBox.conflict _ _ _ _ _ _ qq390 qq391 qq408 qq411 _ _ 2 _ (Cash.L.refute _ _ qq415) (@Cash.L.topD ℝ qq7 qq386) (Cash.L.negD _ _ 1 qq406
                                                                            (Cash.L.packD _ _ qq402)) qq380 (@Eq.refl Bool true) :); have qq420 := (Cash.L.negD _ _ _ qq419 (Cash.L.refute _ _ qq417) :); have qq421 := (@Cash.L.unpackD ℝ qq7
                                                                            (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq383) qq410) Cash.Proof.Kind.gt qq420 :); have qq440 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq421 qq439
                                                                            (@Cash.Proof.both ℝ _ _ qq410 qq384 _ _ qq362 qq362 (@Cash.Proof.cLeaf ℝ _ qq383 _ _ (@Eq.refl Bool true)) (@Cash.Proof.right1 ℝ _ qq362 qq388 qq410 _ qq362
                                                                            (@Cash.Proof.cLeaf ℝ _ qq387 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ qq362)) (@Cash.Proof.azl ℝ _ qq362)) :);
                                                                            have qq441 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq379 qq440 qq422 :); (Cash.Proof.hfalse qq441 :)
                                                                          exact Classical.byContradiction qq442))
  exact a.trans ((add_le_add_left ((pi m).merit_le_score x) _).trans
    (((spot m j).leaf x C small (spot_noise m j) (spot_inj m j)).trans
      (add_le_add_left ((q j).award_lift C u) _)))

lemma lot_fee [Nonempty J] :
    t.I.fee (pi q).src.vol / t.I.G ≤ ∑ j, t.I.fee (q j).src.vol / t.I.G := by
  rw [pi_vol,← Finset.sum_div]
  unfold Inv.Scale.fee
  rw [Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1 qqi2
   let qq2 := t.I
   let qq3 : ℝ := Nat.cast qq2.G
   let qq4 := qq3 ^ 64
   let qq5 := Inv.Scale.dust qq2 + (∑ j, Shape.vol (q j).src) / qq4
   let qq6 : ℝ := Nat.cast (Fintype.card J)
   let qq7 := ∑ i, Shape.vol (q i).src
   let qq8 := qq6 * Inv.Scale.dust qq2 + qq7 / qq4
   let qq10 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let qq11 := Cash.Proof.pre qq6 1 Cash.Proof.eps
   let qq12 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq11
   let qq13 := Cash.Proof.pre (Cash.L.Lg qq12) 1 Cash.Proof.eps
   let qq14 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq13
   have qq15 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq12
   have qq16 := @Cash.Proof.cLeaf ℝ qq10 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq17 := Cash.Proof.left0 _ _ _ _ _ qq16 (@Cash.Proof.azl ℝ qq10 qq12)
   have qq18 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq10 (⟨1, 0, 0⟩) rfl)
   have qq19 := @Nat.cast_one ℝ Real.instRing.toAddGroupWithOne.toAddMonoidWithOne
   have qq20 := congrFun' (@congrArg _ (ℝ → Prop) _ _ LE.le (Eq.symm qq19)) (Nat.cast (Fintype.card J))
   have qq21 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ Real.instIsOrderedAddMonoid
   have qq22 := @FloorSemiring.instCharZero ℝ Real.instRing.toSemiring Real.partialOrder FloorRing.toFloorSemiring
   have qq23 := @Nat.cast_le _ _ _ qq21 Real.instZeroLEOneClass qq22 1 (Fintype.card J)
   have qq24 := cast (Eq.symm (Eq.trans qq20 (propext qq23))) (@Fintype.card_pos _ _ qqi2)
   have qq25 := @Cash.Proof.cLeaf ℝ qq10 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq10) qq25
   have qq27 := @Cash.Proof.ajs ℝ qq10 qq12 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have qq28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq10 qq6) qq26 qq27
   have qq29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq28 qq24
   have qq30 := @Cash.Proof.cLeaf ℝ qq10 qq11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq31 := Cash.Proof.both _ _ _ _ _ _ _ qq16 qq30 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq32 := @Cash.Proof.cLeaf ℝ qq10 qq11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq33 := Cash.Proof.both _ _ _ _ _ _ _ qq25 qq32 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq34 := Cash.L.negD _ _ 6 qq33 (Cash.L.negD _ _ 5 qq31 (Cash.L.packD _ _ qq29))
   have qq36 := fun (qq9 : Cash.L.D qq14 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq15 (@Cash.L.linkOne ℝ qq10 Cash.L.Rules.realLaw) qq17 (@Cash.Proof.azr ℝ qq10 qq14) _ 1 5 _ (@Cash.L.topD ℝ qq10 qq12) qq18 qq34 qq9 rfl
   have qq37 := @Cash.L.unpackD ℝ qq10 qq14 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq36)
   let qq39 := Inv.Scale.H qq2
   let qq40 := qq39⁻¹
   let qq41 := Cash.Proof.pre qq40 1 Cash.Proof.eps
   let qq42 := Cash.Proof.pre qq6 1 qq41
   let qq43 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq42
   let qq44 := Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps
   let qq45 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq44
   let qq46 := Cash.Proof.pre (Real.log qq40) 1 Cash.Proof.eps
   let qq47 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq46
   let qq48 := Cash.Proof.node qq45 qq47
   have qq49 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq43
   have qq51 := Cash.Proof.preL qq6 _ _ _ 1 (@Cash.Proof.epsL ℝ qq10 qq41)
   have qq52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq51 rfl
   have qq55 := fun (qq53 : Cash.L.D qq12 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq15 (@Cash.L.linkOne ℝ qq10 Cash.L.Rules.realLaw) qq17 (@Cash.Proof.azr ℝ qq10 qq14) _ 1 5 _ qq53 qq18 qq34 (@Cash.L.topD ℝ qq10 qq14) rfl
   let qq57 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq41
   have qq61 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq10) (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq62 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.invOther ℝ _ qq39 qq39 _ qq57 (@Cash.Proof.normAtom ℝ _ qq39) (@Cash.Proof.normAtom ℝ _ qq39) (@Cash.Proof.normAtom ℝ _ qq40)) qq61 (@Cash.Proof.azr ℝ qq10 qq57)
   let qq67 := Cash.Proof.pre qq39 1 Cash.Proof.eps
   have qq68 := @Cash.Proof.cLeaf ℝ qq10 qq67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq69 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq10 qq39) qq68
   let qq70 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq67
   have qq71 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq10) qq69 (@Cash.Proof.azl ℝ qq10 qq70)
   let qq74 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq67
   let qq75 := t.n
   have qq76 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) qq61 (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ qq10 qq75)
   have qq77 := And.right (And.right (And.right (Dial.pay t.toDial)))
   let qq78 : ℝ := Cash.Proof.pre (Nat.cast qq75) 1 Cash.Proof.eps
   have qq79 := @Cash.Proof.cLeaf ℝ qq10 qq78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq80 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq10 (Nat.cast qq75)) qq79
   let qq81 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq78
   have qq82 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq10 qq39) qq80 (@Cash.Proof.aj ℝ qq10 qq74 qq81)
   have qq83 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq82 (And.left (And.right (And.right qq77)))
   have qq84 := @Cash.Proof.cLeaf ℝ qq10 qq78 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq85 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq78
   have qq86 := @Cash.Proof.both ℝ _ qq74 qq81 qq70 qq85 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq68 qq84 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq87 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq85
   have qq88 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq10 qq39) (@Cash.Proof.normAtom ℝ qq10 (Real.log qq39))
   have qq89 := @Cash.Proof.cLeaf ℝ qq10 qq67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq90 := @Cash.Proof.left0 ℝ _ qq70 qq85 qq74 Cash.Proof.z qq85 qq89 (@Cash.Proof.azl ℝ qq10 qq85)
   let qq91 := Cash.Proof.pre (Real.log qq39) 1 Cash.Proof.eps
   have qq92 := @Cash.Proof.cLeaf ℝ qq10 qq91 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq93 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq85) 1 Cash.Proof.eps)
   have qq94 := Cash.Proof.left1 _ _ _ _ _ qq92 (@Cash.Proof.azr ℝ qq10 qq93)
   have qq95 := @Cash.L.topD ℝ qq10 (Cash.Proof.node qq93 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq91))
   have qq97 := fun (qq73 : Cash.L.D qq74 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq87 qq88 qq90 qq94 5 _ 6 _ (Cash.L.packD _ _ qq76) qq73 (Cash.L.negD _ _ 5 qq86 (Cash.L.packD _ _ qq83)) qq95 (@Eq.refl Bool true)
   have qq99 := fun (qq66 : qq39 < 0) => have qq72 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq71 qq66 :); have qq98 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ qq72) (Cash.L.negD _ _ _ qq68 (Cash.L.refute _ _ qq97)) :);
     (Cash.L.botD _ qq98 :)
   have qq101 := fun (qq59 : Cash.L.D qq57 2) => have qq65 := (fun (qq60 : 0 ≤ qq39⁻¹) => have qq63 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq62 qq60 :); have qq64 := (Cash.L.intersect _ 5 _ (Cash.L.packD _ _ qq63) qq59 :);
     (Cash.L.botD _ qq64 :) :); (Or.elim (And.left (@Cash.Rules.inv_rule ℝ qq10 qq39)) qq65 qq99 :)
   have qq103 := fun (qq58 : Cash.L.D qq43 2) => Cash.L.Product.conflict _ _ _ qq52 _ _ _ (Cash.L.refute _ _ qq55) (Cash.L.refute _ _ qq101) qq58 rfl
   let qq105 := qq3⁻¹
   let qq106 := Cash.Proof.pre qq105 1 Cash.Proof.eps
   have qq107 := Cash.Proof.preL qq40 _ _ _ 1 (@Cash.Proof.epsL ℝ qq10 qq106)
   have qq108 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL qq6 _ _ _ 1 qq107) (@Eq.refl Bool true)
   have qq109 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq107 rfl
   let qq110 := Cash.Proof.pre qq40 1 qq106
   let qq111 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq110
   let qq112 := Cash.Proof.pre qq6 1 qq110
   let qq113 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq112
   have qq114 := Cash.Proof.mulL _ _ _ _ _ _ qq109 qq108 (@Cash.Proof.ajs ℝ qq10 qq111 qq113)
   let qq121 := Cash.Proof.pre qq3 1 Cash.Proof.eps
   have qq122 := @Cash.Proof.cLeaf ℝ qq10 qq121 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq123 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq10 qq3) qq122
   have qq124 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq121)
   have qq125 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq10) qq123 qq124
   have qq127 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq3 _ _ _ _ (@Cash.Proof.normAtom ℝ qq10 qq3) qq61 (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ qq10 qq2.G)
   have qq129 := fun (qq120 : qq3 < 0) => have qq126 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq125 qq120 :); have qq128 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ qq126) (Cash.L.negD _ _ 5 qq122 (Cash.L.packD _ _ qq127)) :);
     (Cash.L.botD _ qq128 :)
   have qq131 := fun (qq115 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ qq106) 2) => have qq119 := (fun (qq116 : 0 ≤ qq105) => have qq117 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq105 _ _ _ _
     (@Cash.Proof.normAtom ℝ _ qq105) qq61 (@Cash.Proof.azr ℝ _ _)) qq116 :); have qq118 := (Cash.L.intersect _ 5 _ (Cash.L.packD _ _ qq117) qq115 :); (Cash.L.botD _ qq118 :) :);
     (Or.elim (And.left (@Cash.Rules.inv_rule ℝ qq10 qq3)) qq119 qq129 :)
   let qq132 := qq4⁻¹
   let qq133 := Cash.Proof.pre qq132 1 Cash.Proof.eps
   have qq134 := Cash.Proof.preL qq7 _ _ _ 1 (@Cash.Proof.epsL ℝ qq10 qq133)
   have qq135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq134 (@Eq.refl Bool true)
   have qq136 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq10 qq7) (@Cash.Proof.normAtom ℝ qq10 qq132) qq135
   have qq137 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq10 qq40) (Eq.trans (@Cash.Rules.div_rule ℝ _ _ qq4) qq136) (@Cash.Proof.aj ℝ _ qq57 _)
   have qq138 := Cash.Proof.preL qq132 _ _ _ 1 (@Cash.Proof.epsL ℝ qq10 qq106)
   let qq139 := Cash.Proof.pre qq132 1 qq106
   have qq140 := @Cash.Proof.preL ℝ _ qq7 qq133 qq106 qq139 1 qq138
   have qq141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq140 (@Eq.refl Bool true)
   let qq142 := Cash.Proof.pre qq7 1 qq139
   let qq143 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq142
   have qq144 := Cash.Proof.mulL _ _ _ _ _ _ qq109 qq141 (@Cash.Proof.ajs ℝ qq10 qq111 qq143)
   have qq145 := Cash.Proof.normMul qq5 _ _ _ _ qq137 (@Cash.Proof.normAtom ℝ qq10 qq105) qq144
   have qq146 := Eq.trans (@Cash.Rules.div_rule ℝ qq10 qq5 qq3) qq145
   have qq147 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq10 qq6) (@Cash.Proof.normAtom ℝ qq10 qq40) qq52
   have qq148 := Cash.Proof.normAdd _ _ _ _ _ qq147 (@Eq.trans ℝ _ _ _ (@Cash.Rules.div_rule ℝ _ qq7 qq4) qq136) (@Cash.Proof.ajs ℝ _ qq43 _)
   have qq149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq6 _ _ _ 1 qq107) rfl
   let qq150 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq112
   have qq151 := Cash.Proof.mulL _ _ _ _ _ _ qq141 qq149 (@Cash.Proof.aj ℝ qq10 qq143 qq150)
   have qq152 := Cash.Proof.normMul qq8 _ _ _ _ qq148 (@Cash.Proof.normAtom ℝ qq10 qq105) qq151
   have qq153 := Eq.trans (@Cash.Rules.div_rule ℝ qq10 qq8 qq3) qq152
   have qq154 := @Cash.Proof.cLeaf ℝ qq10 qq142 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq155 := @Cash.Proof.cLeaf ℝ qq10 qq112 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq156 := @Cash.Proof.both ℝ _ qq143 qq150 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq142) qq113 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq154 qq155 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq157 := Cash.Proof.normSub _ _ _ _ _ qq146 (Cash.Proof.normNeg _ _ _ qq153 qq156) (@Cash.Proof.left0 ℝ _ qq143 qq111 _ qq113 _ (@Cash.Proof.right0 ℝ _ _ qq113 qq143 _ qq113 qq154 (@Cash.Proof.azl ℝ _ qq113))
     (@Cash.Proof.aj ℝ _ qq113 qq111))
   have qq159 := @Cash.Proof.cLeaf ℝ qq10 qq112 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq160 := @Cash.Proof.cLeaf ℝ qq10 qq110 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq161 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq110
   have qq162 := @Cash.Proof.both ℝ _ qq113 qq111 qq150 qq161 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq159 qq160 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq163 := @Cash.Proof.cLeaf ℝ qq10 qq110 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq164 := @Cash.Proof.both ℝ _ qq150 qq161 qq113 qq111 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq155 qq163 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq168 := @Cash.Proof.cLeaf ℝ qq10 qq41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq169 := @Cash.Proof.cLeaf ℝ qq10 qq42 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq170 := Cash.Proof.both _ _ _ _ _ _ _ qq168 qq169 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq178 := @Cash.Proof.cLeaf ℝ qq10 qq44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq179 := @Cash.Proof.cLeaf ℝ qq10 qq46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq180 := Cash.Proof.both _ _ _ _ _ _ _ qq178 qq179 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   let qq182 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq46
   let qq185 := Cash.Proof.node qq48 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq13)
   have qq186 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq10 qq40) (@Cash.Proof.normAtom ℝ _ _)
   have qq187 := @Cash.Proof.left1 ℝ _ qq45 qq47 qq182 Cash.Proof.z qq45 qq179 (@Cash.Proof.azr ℝ qq10 qq45)
   have qq188 := @Cash.Proof.cLeaf ℝ qq10 qq13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq189 := @Cash.Proof.both ℝ _ qq48 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq13) qq182 qq14 qq45 Cash.Proof.z qq45 qq187 qq188 (@Cash.Proof.azr ℝ qq10 qq45)
   have qq190 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq15 qq186 qq49 qq52 (@Cash.Proof.ajs ℝ qq10 qq14 qq182) qq189
   have qq195 := @Cash.Proof.cLeaf ℝ qq10 qq13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq197 := fun (qq1 : ¬qq5 / qq3 ≤ qq8 / qq3) => have qq158 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq157 (@Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq165 := (Cash.L.negD _ _ 2 qq164 (Cash.L.negD _ _ 1 qq162
     (Cash.L.packD _ _ qq158)) :); have qq167 := (fun (qq104 : Cash.L.D (Cash.Proof.node qq57 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq42)) 6) => Cash.L.Product.conflict _ _ _ qq114 _ _ 1 qq104 (Cash.L.refute _ _ qq131) qq165 rfl :);
     have qq171 := (Cash.L.negD _ _ _ qq170 (Cash.L.refute _ _ qq167) :); have qq173 := (fun (qq56 : Cash.L.D qq57 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq49 (@Cash.L.linkGiven ℝ _ _ qq40 qq57 _ (@Cash.Proof.normAtom ℝ _ qq40)
     (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.left0 ℝ _ _ qq43 qq57 _ qq43 (@Cash.Proof.cLeaf ℝ _ qq41 _ _ rfl) (@Cash.Proof.azl ℝ _ qq43)) (@Cash.Proof.left1 ℝ _ qq45 qq47 _ _ qq45 (@Cash.Proof.cLeaf ℝ _ qq46 _ _ rfl)
     (@Cash.Proof.azr ℝ _ qq45)) _ _ 2 _ (Cash.L.refute _ _ qq103) qq56 qq171 (@Cash.L.topD ℝ qq10 qq48) rfl :); have qq175 := (fun (qq50 : Cash.L.D qq43 6) => Cash.L.Product.conflict _ _ _ qq52 _ _ _ (Cash.L.refute _ _ qq55)
     (Cash.L.refute _ _ qq173) qq50 rfl :); have qq177 := (fun (qq38 : Cash.L.D qq48 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq49 (@Cash.L.linkGiven ℝ _ _ qq40 _ _ (@Cash.Proof.normAtom ℝ _ qq40) (@Cash.Proof.normAtom ℝ _ _))
     (@Cash.Proof.left0 ℝ _ _ qq43 _ _ qq43 (@Cash.Proof.cLeaf ℝ _ qq41 _ _ rfl) (@Cash.Proof.azl ℝ _ qq43)) (@Cash.Proof.left1 ℝ _ qq45 qq47 _ _ qq45 (@Cash.Proof.cLeaf ℝ _ qq46 _ _ rfl) (@Cash.Proof.azr ℝ _ qq45)) _ _ 2 _
     (Cash.L.refute _ _ qq175) (@Cash.L.topD ℝ qq10 qq57) qq171 qq38 rfl :); have qq181 := (Cash.L.negD _ _ _ qq180 (Cash.L.refute _ _ qq177) :); have qq183 := (@Cash.L.unpackD ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 1, 0⟩ qq44) qq182) Cash.Proof.Kind.gt qq181 :); have qq191 := (@Cash.L.weaken ℝ _ qq43 1 3 rfl (Cash.L.refute _ _ qq175) :); have qq192 := (fun (qq184 : Cash.L.D qq185 3) => Cash.L.orClash _ _ _ _ qq190 qq191 qq184 :);
     have qq193 := (@Cash.L.unpackD ℝ qq10 qq185 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq192) :); have qq194 := (Cash.Proof.hadd _ _ _ _ _ qq183 qq193 (@Cash.Proof.right0 ℝ _ qq48 _ _ _ _ (@Cash.Proof.both ℝ _ _ qq182 qq45 qq47 _ _ _
     (@Cash.Proof.cLeaf ℝ _ qq44 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ qq46 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ _)) :);
     have qq196 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq37 qq194 qq195 :); (Cash.Proof.hfalse qq196 :)
   exact Classical.byContradiction qq197)

include C in
lemma void [IsEmpty J] (m : ℝ) :
    (pi q).award ≤ ∑ j, ((q j).award + m * (t.I.fee (q j).src.vol / t.I.G)) := by
  apply (award_upper _ C).trans
  rw [pi_vol]
  simp

include C h in
/-- Balanced tree bound charging each leaf at each level. -/
lemma Series.depth (len : Fintype.card J ≤ t.I.H) (good : ∀ j, P (q j))
    (d : ℕ) (wide : Fintype.card J ≤ 2^d) :
    (pi q).award ≤ ∑ j, ((q j).award + ((d:ℝ)+1) * (t.I.fee (q j).src.vol / t.I.G)) := by
  classical
  induction d generalizing J with
  | zero =>
    rcases isEmpty_or_nonempty J with e|j
    · exact void C q _
    rw [pow_zero,Fintype.card_le_one_iff_subsingleton] at wide
    have : Unique J := ⟨⟨j.some⟩,fun _ => Subsingleton.elim ..⟩
    have h := h.single C q good default
    rw [pi_vol] at h
    simpa only [Fintype.sum_unique,Nat.cast_zero,zero_add,one_mul] using h
  | succ d ih =>
    rcases isEmpty_or_nonempty J with e|e
    · exact void C q _
    obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq (show
      min (2^d) (Fintype.card J) ≤ Finset.univ.card (α := J) by simp)
    obtain ⟨p,np⟩ : ∃ p : J → Prop, Nat.card (Subtype p) = min (2^d) (Fintype.card J) :=
      ⟨(· ∈ s), (Nat.card_eq_fintype_card (α := ↥s)).trans ((Fintype.card_coe s).trans hs)⟩
    have n := (Nat.card_eq_fintype_card (α := Subtype p)).symm.trans np
    have l : Fintype.card (Subtype p) ≤ 2^d := n.trans_le (min_le_left ..)
    have r' : Fintype.card {j // ¬p j} ≤ 2^d := by
      rw [Fintype.card_subtype_compl,n]
      rw [pow_succ] at wide
      omega
    apply (h.binary C q len good p).trans
    apply (add_le_add (add_le_add
      (ih _ (len_sub len p) (fun j => good j.val) l)
      (ih _ (len_sub len (fun j => ¬p j)) (fun j => good j.val) r'))
      (lot_fee q)).trans
    let f (j : J) := (q j).award + ((d:ℝ)+1) * (t.I.fee (q j).src.vol / t.I.G)
    rw [Fintype.sum_subtype_add_sum_subtype p f,← Finset.sum_add_distrib]
    exact le_of_eq (Finset.sum_congr rfl (fun j _ => by dsimp [f]; push_cast; ring))

lemma len_depth (len : Fintype.card J ≤ t.I.H) :
    Fintype.card J ≤ 2^(t.I.J^5) := by
  have h : Fintype.card J ≤ t.I.M ^ (t.I.J^4) := by
    unfold Inv.Scale.H at len
    exact_mod_cast len
  apply (h.trans (Nat.pow_le_pow_left t.I.M_le _)).trans
  rw [← pow_mul,pow_succ' t.I.J 4]

include C h in
set_option maxHeartbeats 4000000 in
/-- Tensorization. -/
theorem Series.tensor (len : Fintype.card J ≤ t.I.H) (good : ∀ j, P (q j)) (x) :
    (pi q).score x ≤ ∑ j, ((q j).award + t.I.fee (q j).src.vol) := by
  rcases isEmpty_or_nonempty J with e|e
  · apply ((pi q).score_le C x).trans
    rw [pi_vol]
    simpa using x.ht_nn
  have dust : t.I.dust^5 ≤ ∑ _ : J, t.I.dust^5 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1
     let qq2 := t.toDial
     let qq3 := Inv.Scale.dust qq2.I ^ 5
     let qq4 : ℝ := Nat.cast (Fintype.card J)
     let qq5 := qq4 * qq3
     let qq7 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let qq8 := Cash.Proof.pre qq4 1 Cash.Proof.eps
     let qq9 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq8
     let qq10 := Cash.Proof.pre (Cash.L.Lg qq9) 1 Cash.Proof.eps
     let qq11 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq10
     have qq12 := @Cash.Proof.cLeaf ℝ qq7 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq13 := Cash.Proof.left0 _ _ _ _ _ qq12 (@Cash.Proof.azl ℝ qq7 qq9)
     have qq14 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 0⟩) rfl)
     have qq15 := @Nat.cast_one ℝ Real.instRing.toAddGroupWithOne.toAddMonoidWithOne
     have qq16 := congrFun' (@congrArg _ (ℝ → Prop) _ _ LE.le (Eq.symm qq15)) (Nat.cast (Fintype.card J))
     have qq17 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ Real.instIsOrderedAddMonoid
     have qq18 := @FloorSemiring.instCharZero ℝ Real.instRing.toSemiring Real.partialOrder FloorRing.toFloorSemiring
     have qq19 := @Nat.cast_le _ _ _ qq17 Real.instZeroLEOneClass qq18 1 (Fintype.card J)
     have qq20 := cast (Eq.symm (Eq.trans qq16 (propext qq19))) (@Fintype.card_pos _ _ e)
     have qq21 := @Cash.Proof.cLeaf ℝ qq7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq7) qq21
     have qq23 := @Cash.Proof.ajs ℝ qq7 qq9 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have qq24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq4) qq22 qq23
     have qq25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq24 qq20
     have qq26 := @Cash.Proof.cLeaf ℝ qq7 qq8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq27 := Cash.Proof.both _ _ _ _ _ _ _ qq12 qq26 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
     have qq28 := @Cash.Proof.cLeaf ℝ qq7 qq8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq29 := Cash.Proof.both _ _ _ _ _ _ _ qq21 qq28 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
     have qq30 := Cash.L.negD _ _ 6 qq29 (Cash.L.negD _ _ 5 qq27 (Cash.L.packD _ _ qq25))
     have qq32 := fun (qq6 : Cash.L.D qq11 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq9) (@Cash.L.linkOne ℝ qq7 Cash.L.Rules.realLaw) qq13 (@Cash.Proof.azr ℝ qq7 qq11) _ 1 5 _
       (@Cash.L.topD ℝ qq7 qq9) qq14 qq30 qq6 rfl
     have qq33 := @Cash.L.unpackD ℝ qq7 qq11 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq32)
     let qq35 := Inv.Scale.H qq2.I
     let qq36 := qq35⁻¹
     let qq37 := Cash.Proof.pre qq36 5 Cash.Proof.eps
     let qq38 := Cash.Proof.pre qq4 1 qq37
     let qq39 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq38
     let qq40 := Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps
     let qq41 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq40
     let qq42 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq37
     let qq43 := Cash.Proof.pre (Cash.L.Lg qq42) 1 Cash.Proof.eps
     let qq44 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq43
     let qq45 := Cash.Proof.node qq41 qq44
     have qq47 := Cash.Proof.preL qq4 _ _ _ 1 (@Cash.Proof.epsL ℝ qq7 qq37)
     have qq48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq47 rfl
     have qq51 := fun (qq49 : Cash.L.D qq9 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq9) (@Cash.L.linkOne ℝ qq7 Cash.L.Rules.realLaw) qq13 (@Cash.Proof.azr ℝ qq7 qq11) _ 1 5 _ qq49 qq14 qq30
       (@Cash.L.topD ℝ qq7 qq11) rfl
     have qq55 := Cash.Proof.preB qq36 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
     have qq56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq55 rfl
     let qq63 := Cash.Proof.pre qq35 1 Cash.Proof.eps
     have qq64 := @Cash.Proof.cLeaf ℝ qq7 qq63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq65 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq35) qq64
     let qq66 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq63
     have qq67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq7) qq65 (@Cash.Proof.azl ℝ qq7 qq66)
     let qq70 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq63
     let qq71 := qq2.n
     have qq72 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ qq7) (@Cash.Proof.azl ℝ qq7 Cash.Proof.z))
       (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ qq7 qq71)
     have qq73 := And.right (And.right (And.right (And.right (Dial.pay qq2))))
     let qq74 : ℝ := Cash.Proof.pre (Nat.cast qq71) 1 Cash.Proof.eps
     have qq75 := @Cash.Proof.cLeaf ℝ qq7 qq74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq76 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq7 (Nat.cast qq71)) qq75
     let qq77 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq74
     have qq78 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq35) qq76 (@Cash.Proof.aj ℝ qq7 qq70 qq77)
     have qq79 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq78 (And.left (And.right qq73))
     have qq80 := @Cash.Proof.cLeaf ℝ qq7 qq74 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let qq81 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq74
     have qq82 := @Cash.Proof.both ℝ _ qq70 qq77 qq66 qq81 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq64 qq80 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
     have qq83 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq35) (@Cash.Proof.normAtom ℝ qq7 (Real.log qq35))
     have qq84 := @Cash.Proof.cLeaf ℝ qq7 qq63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq85 := @Cash.Proof.left0 ℝ _ qq66 qq81 qq70 Cash.Proof.z qq81 qq84 (@Cash.Proof.azl ℝ qq7 qq81)
     let qq86 := Cash.Proof.pre (Real.log qq35) 1 Cash.Proof.eps
     have qq87 := @Cash.Proof.cLeaf ℝ qq7 qq86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let qq88 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq81) 1 Cash.Proof.eps)
     have qq89 := Cash.Proof.left1 _ _ _ _ _ qq87 (@Cash.Proof.azr ℝ qq7 qq88)
     have qq90 := @Cash.L.topD ℝ qq7 (Cash.Proof.node qq88 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq86))
     have qq92 := fun (qq69 : Cash.L.D qq70 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq81) qq83 qq85 qq89 5 _ 6 _ (Cash.L.packD _ _ qq72) qq69 (Cash.L.negD _ _ 5 qq82
       (Cash.L.packD _ _ qq79)) qq90 (@Eq.refl Bool true)
     have qq94 := fun (qq62 : qq35 < 0) => have qq68 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq67 qq62 :); have qq93 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ qq68) (Cash.L.negD _ _ _ qq64 (Cash.L.refute _ _ qq92)) :);
       (Cash.L.botD _ qq93 :)
     have qq96 := fun (qq57 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq36 1 Cash.Proof.eps)) 2) => have qq61 := (fun (qq58 : 0 ≤ qq35⁻¹) => have qq59 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _
       (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ qq35 qq35 _ _ (@Cash.Proof.normAtom ℝ _ qq35) (@Cash.Proof.normAtom ℝ _ qq35) (@Cash.Proof.normAtom ℝ _ qq36)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
       (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) qq58 :); have qq60 := (Cash.L.intersect _ 5 _ (Cash.L.packD _ _ qq59) qq57 :); (Cash.L.botD _ qq60 :) :);
       (Or.elim (And.left (@Cash.Rules.inv_rule ℝ qq7 qq35)) qq61 qq94 :)
     have qq98 := fun (qq54 : Cash.L.D qq42 2) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ qq37 _ _ _ (@Cash.Proof.preB ℝ _ qq36 _ _ _ 4 1 (@Cash.Proof.epsL ℝ _ _)) rfl) 5 _ _ (Cash.L.packD _ _ (Cash.Proof.hsq _ _ qq56))
       (Cash.L.refute _ _ qq96) qq54 rfl
     have qq100 := fun (qq53 : Cash.L.D qq39 2) => Cash.L.Product.conflict _ _ _ qq48 _ _ _ (Cash.L.refute _ _ qq51) (Cash.L.refute _ _ qq98) qq53 rfl
     have qq101 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq7 qq36)
     have qq102 := Cash.Proof.preB qq36 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
     have qq103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq102 rfl
     have qq104 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq101 qq103) qq56
     have qq105 := Cash.Proof.preB qq36 _ _ _ 4 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
     have qq106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq105 rfl
     have qq107 := Cash.Proof.powSucc _ _ _ _ _ qq104 (@Cash.Proof.normAtom ℝ qq7 qq36) qq106
     have qq108 := @Cash.Proof.normMul ℝ _ qq4 qq3 qq9 qq42 qq39 (@Cash.Proof.normAtom ℝ qq7 qq4) qq107 qq48
     have qq109 := @Cash.Proof.cLeaf ℝ qq7 qq38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let qq110 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq38
     have qq111 := @Cash.Proof.normNeg ℝ _ qq5 qq39 qq110 qq108 qq109
     have qq112 := Cash.Proof.normSub qq3 _ _ _ _ qq107 qq111 (@Cash.Proof.aj ℝ qq7 qq42 qq110)
     have qq114 := @Cash.Proof.cLeaf ℝ qq7 qq37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq115 := @Cash.Proof.cLeaf ℝ qq7 qq38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq116 := @Cash.Proof.both ℝ _ qq42 qq110 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq37) qq39 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq114 qq115 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
     have qq123 := @Cash.Proof.cLeaf ℝ qq7 qq40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq124 := @Cash.Proof.cLeaf ℝ qq7 qq43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq125 := Cash.Proof.both _ _ _ _ _ _ _ qq123 qq124 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
     let qq127 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq43
     let qq130 := Cash.Proof.node qq45 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq10)
     have qq131 := @Cash.Proof.left1 ℝ _ qq41 qq44 qq127 Cash.Proof.z qq41 qq124 (@Cash.Proof.azr ℝ qq7 qq41)
     have qq132 := @Cash.Proof.cLeaf ℝ qq7 qq10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq133 := @Cash.Proof.both ℝ _ qq45 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq10) qq127 qq11 qq41 Cash.Proof.z qq41 qq131 qq132 (@Cash.Proof.azr ℝ qq7 qq41)
     have qq134 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq9) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq42) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq39) qq48
       (@Cash.Proof.ajs ℝ qq7 qq11 qq127) qq133
     have qq139 := @Cash.Proof.cLeaf ℝ qq7 qq10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq141 := fun (qq1 : ¬qq3 ≤ qq5) => have qq113 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq112 (Cash.Proof.negLE _ _ _ qq1) :); have qq118 := (fun (qq52 : Cash.L.D qq42 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
       (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq39) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq42) (@Cash.Proof.left0 ℝ _ _ qq39 qq42 _ qq39 (@Cash.Proof.cLeaf ℝ _ qq37 _ _ rfl) (@Cash.Proof.azl ℝ _ qq39))
       (@Cash.Proof.left1 ℝ _ qq41 qq44 _ _ qq41 (@Cash.Proof.cLeaf ℝ _ qq43 _ _ rfl) (@Cash.Proof.azr ℝ _ qq41)) _ _ 2 _ (Cash.L.refute _ _ qq100) qq52 (Cash.L.negD _ _ 1 qq116 (Cash.L.packD _ _ qq113)) (@Cash.L.topD ℝ qq7 qq45) rfl :);
       have qq120 := (fun (qq46 : Cash.L.D qq39 6) => Cash.L.Product.conflict _ _ _ qq48 _ _ _ (Cash.L.refute _ _ qq51) (Cash.L.refute _ _ qq118) qq46 rfl :); have qq122 := (fun (qq34 : Cash.L.D qq45 5) =>
       Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq39) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq42) (@Cash.Proof.left0 ℝ _ _ qq39 qq42 _ qq39 (@Cash.Proof.cLeaf ℝ _ qq37 _ _ rfl)
       (@Cash.Proof.azl ℝ _ qq39)) (@Cash.Proof.left1 ℝ _ qq41 qq44 _ _ qq41 (@Cash.Proof.cLeaf ℝ _ qq43 _ _ rfl) (@Cash.Proof.azr ℝ _ qq41)) _ _ 2 _ (Cash.L.refute _ _ qq120) (@Cash.L.topD ℝ qq7 qq42) (Cash.L.negD _ _ 1 qq116
       (Cash.L.packD _ _ qq113)) qq34 rfl :); have qq126 := (Cash.L.negD _ _ _ qq125 (Cash.L.refute _ _ qq122) :); have qq128 := (@Cash.L.unpackD ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq40) qq127) Cash.Proof.Kind.gt qq126 :);
       have qq135 := (@Cash.L.weaken ℝ _ qq39 1 3 rfl (Cash.L.refute _ _ qq120) :); have qq136 := (fun (qq129 : Cash.L.D qq130 3) => Cash.L.orClash _ _ _ _ qq134 qq135 qq129 :); have qq137 := (@Cash.L.unpackD ℝ qq7 qq130 Cash.Proof.Kind.eq
       (Cash.L.refute _ _ qq136) :); have qq138 := (Cash.Proof.hadd _ _ _ _ _ qq128 qq137 (@Cash.Proof.right0 ℝ _ qq45 _ _ _ _ (@Cash.Proof.both ℝ _ _ qq127 qq41 qq44 _ _ _ (@Cash.Proof.cLeaf ℝ _ qq40 _ _ (@Eq.refl Bool true))
       (@Cash.Proof.cLeaf ℝ _ qq43 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ _)) :); have qq140 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq33 qq138 qq139 :); (Cash.Proof.hfalse qq140 :)
     exact Classical.byContradiction qq141)
  apply ((pi q).score_award C (h.small_lot q len good) x).trans
  apply (add_le_add (h.depth C q len good _ (len_depth len)) dust).trans
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [add_assoc]
  apply add_le_add le_rfl
  (set_option backward.isDefEq.respectTransparency false in
   let qq2 := t.toDial
   let qq3 := qq2.I
   let qq4 := qq3.J
   let qq5 := Shape.vol (q j).src
   let qq6 := Inv.Scale.fee qq3 qq5
   let qq7 : ℝ := Nat.cast qq3.G
   let qq8 := Inv.Scale.dust qq3 ^ 5
   let qq10 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let qq11 : ℝ := Nat.cast qq4
   let qq12 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq11 5 Cash.Proof.eps)
   let qq13 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq12
   let qq14 := Cash.Proof.pre (Cash.L.Lg qq13) 1 Cash.Proof.eps
   let qq15 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq14
   let qq16 := Cash.Proof.pre (Cash.L.Lg qq12) 1 Cash.Proof.eps
   let qq17 := Cash.Proof.node qq15 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq16)
   have qq18 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq13
   have qq19 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq12
   have qq20 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq12
   let qq23 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq11 4 Cash.Proof.eps)
   let qq25 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq11 2 Cash.Proof.eps)
   let qq27 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq11 1 Cash.Proof.eps)
   have qq28 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq27
   have qq29 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have qq30 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps) rfl
   have qq31 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
   have qq32 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
     (@Cash.Proof.epsL ℝ _ _) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) qq29 (@Cash.Proof.hpos ℝ qq10 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq10 (⟨2, 0, 0⟩) rfl) qq30 qq31
   have qq33 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps) rfl
   have qq34 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
   have qq35 := Cash.L.assemble _ _ _ _ _ _ qq32 qq32 (@Cash.Proof.hpos ℝ qq10 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq10 (⟨8, 0, 0⟩) rfl) qq33 qq34
   have qq36 := Cash.Proof.mLeaf _ _ _ (⟨125, 0, 0⟩) (⟨125, 0, 0⟩) (⟨15625, 0, 0⟩) (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps) rfl
   have qq37 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
   have qq38 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
   have qq39 := Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨5, 0, 0⟩) (⟨125, 0, 0⟩) (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps) rfl
   have qq40 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
   have qq41 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
     (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) qq38 (@Cash.Proof.hpos ℝ qq10 (⟨25, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq10 (⟨5, 0, 0⟩) rfl) qq39 qq40
   have qq42 := Cash.L.assemble _ _ _ _ _ _ qq41 qq41 (@Cash.Proof.hpos ℝ qq10 (⟨125, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq10 (⟨125, 0, 0⟩) rfl) qq36 qq37
   have qq43 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps) rfl
   have qq44 := Cash.L.assemble _ _ _ _ _ _ qq35 qq42 (@Cash.Proof.hpos ℝ qq10 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq10 (⟨15625, 0, 0⟩) rfl) qq43 (@Cash.Proof.aj ℝ _ _ _)
   have qq45 := @Cash.Proof.cLeaf ℝ qq10 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
   have qq46 := Cash.Proof.left0 _ _ _ _ _ qq45 (@Cash.Proof.azl ℝ qq10 qq27)
   have qq47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps) rfl
   have qq48 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq10 (⟨1, 0, 0⟩) rfl)
   have qq49 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq10 (⟨1000000, 0, 0⟩) rfl) qq47 qq48
   have qq50 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ qq10 10)
   have qq51 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps) rfl
   have qq52 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps) rfl
   have qq53 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq50 qq51) (@Cash.Proof.normNat ℝ qq10 10) qq52
   have qq54 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps) rfl
   have qq55 := Eq.trans (@Cash.Rules.castNatPow ℝ qq10 10 6) (Cash.Proof.powDouble _ _ _ _ qq53 qq54)
   have qq56 := @Cash.Proof.cLeaf ℝ qq10 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
   have qq57 := @Cash.Proof.ajs ℝ qq10 qq27 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps)
   have qq58 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq10 qq11) (Cash.Proof.normNeg _ _ _ qq55 qq56) qq57
   have qq59 := @Cash.Proof.sendCmp ℝ qq10 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge (10 ^ 6) qq4 (Inv.Scale.large qq3)
   have qq60 := Cash.L.packD _ _ (Cash.Proof.certify _ _ _ _ qq58 qq59)
   have qq61 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq11 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq62 := Cash.Proof.both _ _ _ _ _ _ _ qq45 qq61 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq63 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps) rfl
   have qq64 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre qq11 1 Cash.Proof.eps)
   have qq65 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) qq64 (@Eq.refl Bool true)
   have qq66 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ (Cash.Proof.pre qq11 1 Cash.Proof.eps))
   have qq67 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq10 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq63 qq65 qq66) (Cash.L.negD _ _ 5 qq62 qq60)
   have qq68 := @Cash.Proof.cLeaf ℝ qq10 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq69 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq11 1 Cash.Proof.eps) (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
   have qq70 := Cash.Proof.both _ _ _ _ _ _ _ qq68 qq69 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps) rfl
   have qq72 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq27
   have qq73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) qq64 rfl
   have qq74 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ qq10 (⟨1000000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq71 qq73 qq72) (Cash.L.negD _ _ _ qq70 qq67)
   have qq75 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
   have qq76 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
   have qq77 := Cash.Proof.both _ _ _ _ _ _ _ qq75 qq76 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   let qq78 := Cash.Proof.pre (Cash.L.Lg qq27) 1 Cash.Proof.eps
   let qq79 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq78
   have qq80 := Cash.Proof.left1 _ _ _ _ _ qq77 (@Cash.Proof.azr ℝ qq10 qq79)
   let qq81 := Cash.Proof.node qq79 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have qq83 := fun (qq26 : Cash.L.D qq27 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq28 qq44 qq46 qq80 _ _ _ _ qq26 qq49 qq74 (@Cash.L.topD ℝ qq10 qq81) (@Eq.refl Bool true)
   have qq85 := fun (qq24 : Cash.L.D qq25 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq11 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq83)
     (Cash.L.refute _ _ qq83) qq24 rfl
   have qq87 := fun (qq22 : Cash.L.D qq23 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq11 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq85)
     (Cash.L.refute _ _ qq85) qq22 rfl
   have qq89 := fun (qq21 : Cash.L.D qq12 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq11 _ _ _ 4 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq87)
     (Cash.L.refute _ _ qq83) qq21 rfl
   have qq91 := fun (qq9 : Cash.L.D qq17 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq18 qq19 qq20 (@Cash.Proof.left1 ℝ _ qq15 _ _ _ qq15 (@Cash.Proof.cLeaf ℝ _ qq16 _ _ rfl) (@Cash.Proof.azr ℝ _ qq15)) _ _ 1 _ (@Cash.L.topD ℝ qq10 qq13)
     (Cash.L.refute _ _ qq89) qq48 qq9 rfl
   have qq92 := @Cash.L.unpackD ℝ qq10 qq17 Cash.Proof.Kind.gt (Cash.L.refute _ _ qq91)
   have qq93 := @Cash.Proof.hpos ℝ qq10 (⟨100000000, 0, 69314718⟩) rfl
   have qq94 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq95 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
   have qq96 := Cash.L.log2Upper _ _ qq29 (Cash.Proof.left1 _ _ _ _ _ qq94 qq95)
   have qq97 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps) rfl
   have qq98 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have qq99 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) qq98 rfl
   have qq100 := Cash.Proof.mulL _ _ _ _ _ _ qq97 qq99 (@Cash.Proof.aj ℝ _ _ _)
   have qq101 := Cash.L.posScaleD _ _ _ 1 qq93 qq100 (Cash.L.packD _ _ qq96)
   have qq102 := @Cash.L.unpackD ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq101
   have qq103 := @Cash.Proof.hpos ℝ qq10 (⟨983073649315275456919, 0, 208332499999⟩) rfl
   have qq104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨983073649315275456919, 0, 208332499999⟩) (⟨983073649315275456919, 0, 208332499999⟩) (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps) rfl
   have qq105 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨983073649315275456919, 0, 208332499999⟩) (⟨0, 567310183752040, 83332⟩) qq98 rfl
   have qq106 := Cash.Proof.mulL _ _ _ _ _ _ qq104 qq105 (@Cash.Proof.aj ℝ _ _ _)
   let qq108 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq14)
   have qq109 := @Cash.Proof.ajs ℝ qq10 qq12 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have qq110 := @Cash.Proof.cLeaf ℝ qq10 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq111 := Cash.Proof.left0 _ _ _ _ _ qq110 (@Cash.Proof.azl ℝ qq10 qq15)
   have qq112 := Cash.Proof.left0 _ _ _ _ _ qq110 (@Cash.Proof.azl ℝ qq10 qq12)
   have qq113 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps) rfl
   have qq114 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq12
   have qq115 := @Cash.Proof.epsL ℝ qq10 (Cash.Proof.pre qq11 5 Cash.Proof.eps)
   have qq116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq115 (@Eq.refl Bool true)
   have qq117 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre qq11 5 Cash.Proof.eps)
   have qq118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq117 (@Eq.refl Bool true)
   have qq119 := Cash.Proof.preB qq11 _ _ _ 5 5 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq119 rfl
   have qq121 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq11 5 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq11 10 Cash.Proof.eps))
   have qq122 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq11 10 Cash.Proof.eps))
   have qq123 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq11 5 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq124 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq11 10 Cash.Proof.eps)))
   have qq125 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ qq113 qq116 qq114) (Cash.Proof.mulR _ _ _ _ _ _ qq118 qq120 qq121) (Cash.Proof.both _ _ _ _ _ _ _ qq122 qq123 qq124)
   have qq127 := Cash.L.linkNeg _ _ _ (@Cash.L.linkOne ℝ qq10 Cash.L.Rules.realLaw) qq68
   have qq128 := Cash.Proof.left0 _ _ _ _ _ qq68 (@Cash.Proof.azl ℝ qq10 qq12)
   have qq130 := fun (qq126 : Cash.L.D qq13 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq19 qq127 qq128 (@Cash.Proof.azr ℝ _ _) _ 2 _ _ (Cash.L.refute _ _ qq89) (Cash.L.negD _ _ 1 qq68 qq48) qq126 (@Cash.L.topD ℝ _ _) rfl
   have qq131 := @Cash.L.topD ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   let qq133 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq16
   let qq135 := qq7 ^ 64
   let qq136 := qq135⁻¹
   let qq137 := Cash.Proof.pre qq7⁻¹ 1 Cash.Proof.eps
   let qq138 := Cash.Proof.pre qq11 5 qq137
   let qq139 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 qq138))
   let qq140 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 qq137))
   let qq141 := Inv.Scale.H qq3
   let qq142 := qq141⁻¹
   let qq143 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq142 1 qq137)
   let qq144 := Cash.Proof.node qq143 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq142 1 qq138))
   let qq145 := Cash.Proof.node (Cash.Proof.node qq139 qq140) qq144
   let qq146 := Cash.Proof.pre (Cash.L.Lg qq145) 1 Cash.Proof.eps
   let qq147 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq142 5 Cash.Proof.eps)
   let qq148 := Cash.Proof.node (Cash.Proof.node qq139 (Cash.Proof.node qq140 qq147)) qq144
   let qq149 := Cash.Proof.pre (Cash.L.Lg qq148) 1 Cash.Proof.eps
   let qq150 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq149
   let qq151 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq146) qq150)
   have qq152 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq148
   have qq153 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq147
   have qq154 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq145
   have qq155 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 qq138)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq156 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 qq137)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq157 := Cash.Proof.left0 _ _ _ _ _ qq156 (@Cash.Proof.azl ℝ qq10 qq147)
   have qq158 := Cash.Proof.both _ _ _ _ _ _ _ qq155 qq157 (@Cash.Proof.azl ℝ qq10 qq147)
   have qq159 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq142 1 qq137) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq160 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq142 1 qq138) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq161 := Cash.Proof.both _ _ _ _ _ _ _ qq159 qq160 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq162 := Cash.Proof.both _ _ _ _ _ _ _ qq158 qq161 (@Cash.Proof.azr ℝ qq10 qq147)
   have qq163 := Cash.Proof.preB qq5 _ _ _ 1 1 (@Cash.Proof.preB ℝ _ qq136 qq138 qq138 _ 1 1 (@Cash.Proof.preB ℝ _ qq11 qq137 qq137 _ 5 5 (@Cash.Proof.preB ℝ _ _ _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps))))
   have qq164 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq163 rfl
   have qq165 := Cash.Proof.preB qq5 _ _ _ 1 1 (@Cash.Proof.preB ℝ _ qq136 qq138 qq137 _ 1 1 (@Cash.Proof.preL ℝ _ qq11 qq137 qq137 _ 5 (@Cash.Proof.preB ℝ _ _ _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps))))
   have qq166 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq165 rfl
   have qq167 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 qq138))
   have qq168 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR qq142 _ _ _ 5 qq167) (@Eq.refl Bool true)
   have qq169 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq5 2 (Cash.Proof.pre qq136 2 (Cash.Proof.pre qq11 5 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq142 5
     (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 qq138))))
   have qq170 := Cash.Proof.mulR _ _ _ _ _ _ qq164 (Cash.Proof.mulR _ _ _ _ _ _ qq166 qq168 qq169) (@Cash.Proof.aj ℝ _ _ _)
   have qq171 := Cash.Proof.preB qq5 _ _ _ 1 1 (@Cash.Proof.preB ℝ _ qq136 qq137 qq138 _ 1 1 (@Cash.Proof.preR ℝ _ qq11 qq137 qq137 _ 5 (@Cash.Proof.preB ℝ _ _ _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps))))
   have qq172 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq171 rfl
   have qq173 := @Cash.Proof.epsL ℝ qq10 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 qq138))
   have qq174 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL qq142 _ _ _ 5 qq173) (@Eq.refl Bool true)
   have qq175 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq5 2 (Cash.Proof.pre qq136 2 (Cash.Proof.pre qq11 5 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq142 5
     (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 qq138))))
   have qq176 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preB ℝ _ qq5 _ _ _ 1 1 (@Cash.Proof.preB ℝ _ qq136 qq137 qq137 _ 1 1 (@Cash.Proof.preB ℝ _ _ _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)))) rfl
   have qq177 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 qq137))
   have qq178 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR qq142 _ _ _ 5 qq177) (@Eq.refl Bool true)
   have qq179 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq5 2 (Cash.Proof.pre qq136 2 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq142 5 (Cash.Proof.pre qq5 1
     (Cash.Proof.pre qq136 1 qq137))))
   have qq180 := @Cash.Proof.epsL ℝ qq10 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 qq137))
   have qq181 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL qq142 _ _ _ 5 qq180) (@Eq.refl Bool true)
   have qq182 := Cash.Proof.preB qq142 _ _ _ 5 5 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq183 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq182 rfl
   have qq184 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq142 5 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 qq137)))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq142 10 Cash.Proof.eps))
   have qq185 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ qq176 qq178 qq179) (Cash.Proof.mulR _ _ _ _ _ _ qq181 qq183 qq184) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
     (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.azl ℝ _ _))
   have qq186 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq172 qq174 qq175) qq185 (@Cash.Proof.ajs ℝ _ _ _)
   have qq187 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq5 2 (Cash.Proof.pre qq136 2 (Cash.Proof.pre qq11 10 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩
     (Cash.Proof.pre qq5 2 (Cash.Proof.pre qq136 2 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq142 10 Cash.Proof.eps)))
   have qq188 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre qq5 2 (Cash.Proof.pre qq136 2 (Cash.Proof.pre qq11 5 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps)))) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq189 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq142 5 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 qq138))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq190 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre qq5 2 (Cash.Proof.pre qq136 2 (Cash.Proof.pre qq11 5 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps)))))
   have qq191 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq5 2 (Cash.Proof.pre qq136 2 (Cash.Proof.pre qq11 10 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩
     (Cash.Proof.pre qq5 2 (Cash.Proof.pre qq136 2 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq142 10 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre qq5 2 (Cash.Proof.pre qq136 2
     (Cash.Proof.pre qq11 5 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps)))))
   have qq192 := Cash.Proof.both _ _ _ _ _ _ _ qq187 (Cash.Proof.both _ _ _ _ _ _ _ qq188 qq189 qq190) qq191
   have qq193 := Cash.Proof.preL qq5 _ _ _ 1 (@Cash.Proof.preL ℝ _ qq136 qq138 qq137 _ 1 (@Cash.Proof.preL ℝ _ qq11 qq137 qq137 _ 5 (@Cash.Proof.preB ℝ _ _ _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps))))
   have qq194 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR qq142 _ _ _ 1 qq193) rfl
   have qq195 := Cash.Proof.preL qq5 _ _ _ 1 (@Cash.Proof.preL ℝ _ qq136 qq138 qq138 _ 1 (@Cash.Proof.preB ℝ _ qq11 qq137 qq137 _ 5 5 (@Cash.Proof.preB ℝ _ _ _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps))))
   have qq196 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR qq142 _ _ _ 1 qq195) rfl
   have qq197 := Cash.Proof.mulR _ _ _ _ _ _ qq194 qq196 (@Cash.Proof.aj ℝ _ _ _)
   have qq198 := Cash.Proof.preR qq142 _ _ _ 1 (@Cash.Proof.preL ℝ _ qq5 _ qq137 _ 1 (@Cash.Proof.preL ℝ _ qq136 qq137 qq137 _ 1 (@Cash.Proof.preB ℝ _ _ _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps))))
   have qq199 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq198 rfl
   have qq200 := Cash.Proof.preB qq142 _ _ _ 5 1 (@Cash.Proof.epsL ℝ qq10 qq137)
   have qq201 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq200 rfl
   have qq202 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq142 1 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq142 6 qq137))
   have qq203 := Cash.Proof.preL qq5 _ _ _ 1 (@Cash.Proof.preL ℝ _ qq136 qq137 qq138 _ 1 (@Cash.Proof.preR ℝ _ qq11 qq137 qq137 _ 5 (@Cash.Proof.preB ℝ _ _ _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps))))
   have qq204 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR qq142 _ _ _ 1 qq203) rfl
   have qq205 := Cash.Proof.preB qq142 _ _ _ 5 1 (@Cash.Proof.epsL ℝ qq10 qq138)
   have qq206 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq205 rfl
   have qq207 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq142 1 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 (Cash.Proof.pre qq11 5 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps)))))) (Cash.Proof.leaf ⟨0, 1, 0⟩
     (Cash.Proof.pre qq142 6 qq138))
   have qq208 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq199 qq201 qq202) (Cash.Proof.mulL _ _ _ _ _ _ qq204 qq206 qq207) (@Cash.Proof.ajs ℝ _ _ _)
   have qq209 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre qq142 1 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 (Cash.Proof.pre qq11 5 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))))) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq210 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq142 6 qq138)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre qq142 1 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 (Cash.Proof.pre qq11 5
     (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))))))
   have qq211 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq142 1 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 (Cash.Proof.pre qq11 10 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps)))))) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 1, 0⟩ (Cash.Proof.pre qq142 6 qq137)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq142 1 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))))))
   have qq212 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq142 6 qq138)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre qq142 1 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 (Cash.Proof.pre qq11 5
     (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))))))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq142 1 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 (Cash.Proof.pre qq11 10 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))))))
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq142 6 qq137)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq142 1 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps)))))))
   have qq213 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq209 qq210) qq211 qq212
   have qq214 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq170 qq186 qq192) (Cash.Proof.mulL _ _ _ _ _ _ qq197 qq208 qq213) (@Cash.Proof.aj ℝ _ _ _)
   have qq215 := Cash.Proof.preR qq5 _ _ _ 1 (@Cash.Proof.preR ℝ _ qq136 qq137 qq138 _ 1 (@Cash.Proof.preR ℝ _ qq11 qq137 qq137 _ 5 (@Cash.Proof.preB ℝ _ _ _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps))))
   have qq216 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL qq142 _ _ _ 1 qq215) rfl
   have qq217 := Cash.Proof.preL qq142 _ _ _ 1 (@Cash.Proof.preR ℝ _ qq5 qq137 _ _ 1 (@Cash.Proof.preR ℝ _ qq136 qq137 qq137 _ 1 (@Cash.Proof.preB ℝ _ _ _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps))))
   have qq218 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq217 rfl
   have qq219 := Cash.Proof.preB qq142 _ _ _ 1 5 (@Cash.Proof.epsR ℝ qq10 qq137)
   have qq220 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq219 rfl
   have qq221 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq142 1 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq142 6 qq137))
   have qq222 := Cash.Proof.mulR _ _ _ _ _ _ qq216 (Cash.Proof.mulR _ _ _ _ _ _ qq218 qq220 qq221) (@Cash.Proof.aj ℝ _ _ _)
   have qq223 := Cash.Proof.preR qq5 _ _ _ 1 (@Cash.Proof.preR ℝ _ qq136 qq138 qq138 _ 1 (@Cash.Proof.preB ℝ _ qq11 qq137 qq137 _ 5 5 (@Cash.Proof.preB ℝ _ _ _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps))))
   have qq224 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL qq142 _ _ _ 1 qq223) rfl
   have qq225 := Cash.Proof.preR qq5 _ _ _ 1 (@Cash.Proof.preR ℝ _ qq136 qq138 qq137 _ 1 (@Cash.Proof.preL ℝ _ qq11 qq137 qq137 _ 5 (@Cash.Proof.preB ℝ _ _ _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps))))
   have qq226 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL qq142 _ _ _ 1 qq225) rfl
   have qq227 := Cash.Proof.preB qq142 _ _ _ 1 5 (@Cash.Proof.epsR ℝ qq10 qq138)
   have qq228 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq227 rfl
   have qq229 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq142 1 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 (Cash.Proof.pre qq11 5 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps)))))) (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq142 6 qq138))
   have qq230 := Cash.Proof.mulR _ _ _ _ _ _ qq224 (Cash.Proof.mulR _ _ _ _ _ _ qq226 qq228 qq229) (@Cash.Proof.ajs ℝ _ _ _)
   have qq231 := Cash.Proof.mulL _ _ _ _ _ _ qq222 qq230 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ qq209 (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have qq232 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preB ℝ _ qq142 qq137 qq138 _ 1 1 (@Cash.Proof.preR ℝ _ qq11 qq137 qq137 _ 5 (@Cash.Proof.preB ℝ _ _ _ _ _ 1 1
     (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)))) rfl
   have qq233 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preB ℝ _ qq142 qq137 qq137 _ 1 1 (@Cash.Proof.preB ℝ _ _ _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps))) rfl
   have qq234 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq142 2 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq142 2 (Cash.Proof.pre qq11 5
     (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))))
   have qq235 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preB ℝ _ qq142 qq138 qq137 _ 1 1 (@Cash.Proof.preL ℝ _ qq11 qq137 qq137 _ 5 (@Cash.Proof.preB ℝ _ _ _ _ _ 1 1
     (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)))) rfl
   have qq236 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preB ℝ _ qq142 qq138 qq138 _ 1 1 (@Cash.Proof.preB ℝ _ qq11 qq137 qq137 _ 5 5 (@Cash.Proof.preB ℝ _ _ _ _ _ 1 1
     (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)))) rfl
   have qq237 := Cash.Proof.mulR _ _ _ _ _ _ qq235 qq236 (@Cash.Proof.aj ℝ _ _ _)
   have qq238 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre qq142 2 (Cash.Proof.pre qq11 5 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq239 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq142 2 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq142 2 (Cash.Proof.pre qq11 10
     (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))))
   have qq240 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre qq142 2 (Cash.Proof.pre qq11 5 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq142 2
     (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq142 2 (Cash.Proof.pre qq11 10 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps)))))
   have qq241 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ qq233 qq232 qq234) qq237 (Cash.Proof.both _ _ _ _ _ _ _ qq238 qq239 qq240)
   have qq242 := Cash.Proof.mulR _ _ _ _ _ _ qq231 qq241 (@Cash.Proof.ajs ℝ _ _ _)
   have qq243 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq5 2 (Cash.Proof.pre qq136 2 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre qq142 2 (Cash.Proof.pre qq11 5
     (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))))
   have qq244 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre qq142 2 (Cash.Proof.pre qq11 5 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq5 2
     (Cash.Proof.pre qq136 2 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq142 10 Cash.Proof.eps))
   have qq245 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq5 2 (Cash.Proof.pre qq136 2 (Cash.Proof.pre qq11 10 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩
     (Cash.Proof.pre qq142 2 (Cash.Proof.pre qq11 5 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq5 2 (Cash.Proof.pre qq136 2 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq142 10 Cash.Proof.eps)))
   have qq246 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq243 qq244) qq245
   have qq247 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre qq5 2 (Cash.Proof.pre qq136 2 (Cash.Proof.pre qq11 5 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq142 2
     (Cash.Proof.pre qq11 10 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))))
   have qq248 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq142 2 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq142 2 (Cash.Proof.pre qq11 10
     (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre qq5 2 (Cash.Proof.pre qq136 2 (Cash.Proof.pre qq11 5 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))))))
   have qq249 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq5 2 (Cash.Proof.pre qq136 2 (Cash.Proof.pre qq11 10 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre qq142 2 (Cash.Proof.pre qq11 5 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq5 2 (Cash.Proof.pre qq136 2 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps)))))
     (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq142 10 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq142 2 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩
     (Cash.Proof.pre qq142 2 (Cash.Proof.pre qq11 10 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre qq5 2 (Cash.Proof.pre qq136 2 (Cash.Proof.pre qq11 5 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps)))))))
   have qq250 := Cash.Proof.both _ _ _ _ _ _ _ qq246 (Cash.Proof.right1 _ _ _ _ _ qq247 qq248) qq249
   have qq251 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq142 6 qq138) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq252 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre qq142 1 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 (Cash.Proof.pre qq11 5 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))))) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) rfl
   have qq253 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre qq142 1 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 (Cash.Proof.pre qq11 5 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))))))
   have qq254 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre qq142 1 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 (Cash.Proof.pre qq11 10 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))))) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq255 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq142 6 qq137) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq256 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre qq142 1 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps)))) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq257 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre qq142 1 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps)))))
   have qq258 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre qq142 1 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 (Cash.Proof.pre qq11 10 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps)))))) (Cash.Proof.leaf ⟨0, 2, 0⟩
     (Cash.Proof.pre qq142 1 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps)))))
   have qq259 := Cash.Proof.both _ _ _ _ _ _ _ qq254 (Cash.Proof.both _ _ _ _ _ _ _ qq255 qq256 qq257) qq258
   have qq260 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre qq142 1 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 (Cash.Proof.pre qq11 5 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps)))))) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 2, 0⟩ (Cash.Proof.pre qq142 1 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 (Cash.Proof.pre qq11 10 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps)))))) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre qq142 1 (Cash.Proof.pre qq5 1
     (Cash.Proof.pre qq136 1 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))))))
   have qq261 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ qq251 qq252 qq253) qq259 qq260
   have qq262 := Cash.Proof.both _ _ _ _ _ _ _ qq250 qq261 (@Cash.Proof.aj ℝ _ _ _)
   have qq264 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq142 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq265 := Cash.Proof.left0 _ _ _ _ _ qq264 (@Cash.Proof.azl ℝ qq10 qq140)
   have qq266 := Cash.Proof.left0 _ _ _ _ _ qq265 (@Cash.Proof.aj ℝ qq10 qq140 qq147)
   have qq267 := @Cash.Proof.aj ℝ qq10 qq139 (Cash.Proof.node qq140 qq147)
   let qq268 := Cash.Proof.pre qq136 1 Cash.Proof.eps
   have qq269 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq5 1 qq268) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq270 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq142 1 qq138))
   have qq271 := @Cash.Proof.aj ℝ qq10 qq143 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq142 1 qq138))
   have qq272 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq269 qq270) qq271
   have qq273 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node qq139 (Cash.Proof.node qq140 qq147)) qq144
   have qq274 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq266 qq267) qq272 qq273
   let qq276 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq142 1 Cash.Proof.eps)
   let qq277 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq5 1 qq268)
   let qq278 := Cash.Proof.node qq276 qq277
   have qq279 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq277
   have qq281 := @Shape.vol_nonneg (Stage.g t.toStage r) ((q j).src)
   have qq282 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq5 _ _ _ _ (@Cash.Proof.normAtom ℝ _ qq5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ qq10 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) qq281
   have qq289 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq10 qq7)
   have qq290 := Cash.Proof.preB qq7 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq291 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq290 rfl
   have qq292 := Cash.Proof.preB qq7 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq293 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq292 rfl
   have qq294 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq289 qq291) qq293
   have qq295 := Cash.Proof.preB qq7 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq296 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq295 rfl
   have qq297 := Cash.Proof.preB qq7 _ _ _ 8 8 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq298 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq297 rfl
   have qq299 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq294 qq296) qq298
   have qq300 := Cash.Proof.preB qq7 _ _ _ 16 16 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq301 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq300 rfl
   have qq302 := Cash.Proof.preB qq7 _ _ _ 32 32 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq303 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq302 rfl
   have qq304 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq299 qq301) qq303
   have qq305 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq7 64 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq306 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq10) (Cash.Proof.normNeg _ _ _ qq304 qq305) (@Cash.Proof.azl ℝ _ _)
   have qq309 := fun (qq288 : qq135 < 0) => have qq307 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq306 qq288 :); have qq308 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ qq307) (@Cash.L.negD ℝ _ _ _ 5 qq305 (@Cash.L.packD ℝ _ _ _
     (@Cash.Proof.hsq ℝ _ _ _ qq303))) :); (Cash.L.botD _ qq308 :)
   have qq311 := fun (qq283 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ qq268) 2) => have qq287 := (fun (qq284 : 0 ≤ qq136) => have qq285 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq136 _ _ _ _
     (@Cash.Proof.normAtom ℝ _ qq136) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) qq284 :); have qq286 := (Cash.L.intersect _ 5 _
     (Cash.L.packD _ _ qq285) qq283 :); (Cash.L.botD _ qq286 :) :); (Or.elim (And.left (@Cash.Rules.inv_rule ℝ qq10 qq135)) qq287 qq309 :)
   have qq312 := Cash.Proof.preL qq5 _ _ _ 1 (@Cash.Proof.epsL ℝ qq10 qq268)
   have qq313 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq312 rfl
   have qq315 := fun (qq280 : Cash.L.D qq277 2) => Cash.L.Product.conflict _ _ _ qq313 5 _ _ (Cash.L.packD _ _ qq282) (Cash.L.refute _ _ qq311) qq280 (@Eq.refl Bool true)
   have qq318 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq10) (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq319 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.invOther ℝ _ qq141 qq141 _ qq276 (@Cash.Proof.normAtom ℝ _ qq141) (@Cash.Proof.normAtom ℝ _ qq141) (@Cash.Proof.normAtom ℝ _ qq142)) qq318 (@Cash.Proof.azr ℝ qq10 qq276)
   have qq324 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq141 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq325 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq10 qq141) qq324
   have qq326 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq141 1 Cash.Proof.eps))
   have qq327 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq10) qq325 qq326
   let qq330 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq141 1 Cash.Proof.eps)
   let qq331 := qq2.n
   have qq332 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) qq318 (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ qq10 qq331)
   have qq333 := And.right (And.right (And.right (And.right (Dial.pay qq2))))
   have qq334 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Nat.cast qq331) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq335 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq10 (Nat.cast qq331)) qq334
   have qq336 := @Cash.Proof.ajs ℝ qq10 qq330 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast qq331) 1 Cash.Proof.eps))
   have qq337 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq10 qq141) qq335 qq336
   have qq338 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq337 (And.left (And.right qq333))
   have qq339 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Nat.cast qq331) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq340 := Cash.Proof.both _ _ _ _ _ _ _ qq339 qq324 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   let qq341 : ℝ := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast qq331) 1 Cash.Proof.eps)
   have qq342 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq341
   have qq343 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq10 qq141) (@Cash.Proof.normAtom ℝ qq10 (Real.log qq141))
   have qq344 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq141 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq345 := Cash.Proof.left1 _ _ _ _ _ qq344 (@Cash.Proof.azr ℝ qq10 qq341)
   have qq346 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Real.log qq141) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq347 := Cash.Proof.pre (Cash.L.Lg qq341) 1 Cash.Proof.eps
   have qq348 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq347)
   have qq349 := @Cash.Proof.cLeaf ℝ qq10 qq347 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq350 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Real.log qq141) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq351 := Cash.Proof.both _ _ _ _ _ _ _ qq350 qq349 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   let qq352 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Real.log qq141) 1 Cash.Proof.eps)
   let qq353 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq347
   let qq354 := Cash.Proof.node qq352 qq353
   have qq355 := Cash.L.negD _ _ _ qq351 (@Cash.L.topD ℝ qq10 qq354)
   have qq357 := fun (qq329 : Cash.L.D qq330 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq342 qq343 qq345 (Cash.Proof.left0 _ _ _ _ _ qq346 qq348) 5 _ 6 7 (Cash.L.packD _ _ qq332) qq329 (Cash.L.negD _ _ 5 qq340
     (Cash.L.packD _ _ qq338)) qq355 (@Eq.refl Bool true)
   have qq358 := Cash.L.negD _ _ _ qq324 (Cash.L.refute _ _ qq357)
   have qq360 := fun (qq323 : qq141 < 0) => have qq328 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq327 qq323 :); have qq359 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ qq328) qq358 :); (Cash.L.botD _ qq359 :)
   have qq362 := fun (qq316 : Cash.L.D qq276 2) => have qq322 := (fun (qq317 : 0 ≤ qq141⁻¹) => have qq320 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq319 qq317 :); have qq321 := (Cash.L.intersect _ 5 _
     (Cash.L.packD _ _ qq320) qq316 :); (Cash.L.botD _ qq321 :) :); (Or.elim (And.left (@Cash.Rules.inv_rule ℝ qq10 qq141)) qq322 qq360 :)
   have qq363 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq142 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq364 := Cash.L.negD _ _ _ qq363 (Cash.L.refute _ _ qq362)
   have qq365 := Cash.L.linkNeg _ _ _ (@Cash.L.linkGiven ℝ _ _ qq142 qq276 _ (@Cash.Proof.normAtom ℝ _ qq142) (@Cash.Proof.normAtom ℝ _ _)) qq363
   have qq366 := Cash.Proof.left0 _ _ _ _ _ qq363 (@Cash.Proof.azl ℝ qq10 qq277)
   let qq367 := Cash.Proof.pre (Real.log qq142) 1 Cash.Proof.eps
   have qq368 := @Cash.Proof.cLeaf ℝ qq10 qq367 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq369 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq277) 1 Cash.Proof.eps))
   have qq370 := @Cash.Proof.cLeaf ℝ qq10 qq367 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq371 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq277) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq372 := Cash.Proof.both _ _ _ _ _ _ _ qq370 qq371 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   let qq373 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq367
   have qq374 := @Cash.L.topD ℝ qq10 (Cash.Proof.node qq373 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq277) 1 Cash.Proof.eps)))
   have qq376 := fun (qq275 : Cash.L.D qq278 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq279 qq365 qq366 (Cash.Proof.left0 _ _ _ _ _ qq368 qq369) _ 6 _ 7 (Cash.L.refute _ _ qq315) qq364 qq275 (Cash.L.negD _ _ _ qq372 qq374)
     (@Eq.refl Bool true)
   have qq377 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq10 qq11)
   have qq378 := Cash.Proof.preB qq11 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq379 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq378 rfl
   have qq380 := Cash.Proof.preB qq11 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq381 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq380 rfl
   have qq382 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq377 qq379) qq381
   have qq383 := Cash.Proof.preB qq11 _ _ _ 4 1 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq384 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq383 rfl
   have qq385 := Cash.Proof.powSucc _ _ _ _ _ qq382 (@Cash.Proof.normAtom ℝ qq10 qq11) qq384
   have qq386 := Eq.trans (@Cash.Rules.castNatPow ℝ qq10 qq4 5) qq385
   have qq387 := Cash.Proof.normAdd _ _ _ _ _ qq386 (@Cash.Proof.normOne ℝ qq10) qq109
   have qq388 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq10 qq142) (@Eq.trans ℝ _ _ qq277 (@Cash.Rules.div_rule ℝ _ qq5 qq135) (@Cash.Proof.normMul ℝ _ qq5 qq136 _ _ qq277 (@Cash.Proof.normAtom ℝ _ qq5)
     (@Cash.Proof.normAtom ℝ _ qq136) qq313)) (@Cash.Proof.aj ℝ qq10 qq276 qq277)
   have qq389 := Cash.Proof.preL qq142 _ _ _ 1 (@Cash.Proof.epsL ℝ qq10 qq137)
   have qq390 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq389 rfl
   have qq391 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ qq5 qq268 qq137 _ 1 (@Cash.Proof.preL ℝ _ qq136 _ qq137 qq137 1 (@Cash.Proof.epsL ℝ qq10 qq137))) rfl
   have qq392 := Cash.Proof.mulL _ _ _ _ _ _ qq390 qq391 (@Cash.Proof.ajs ℝ qq10 qq143 qq140)
   have qq393 := Cash.Proof.normMul (Inv.Scale.dust qq3 + qq5 / qq135) _ _ _ _ qq388 (@Cash.Proof.normAtom ℝ _ _) qq392
   have qq394 := Eq.trans (@Cash.Rules.div_rule ℝ qq10 qq6 qq7) qq393
   have qq395 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR ℝ _ qq5 _ _ _ 1 (@Cash.Proof.preR ℝ _ qq136 _ qq137 qq138 1 (@Cash.Proof.preL ℝ _ qq11 _ qq137 qq137 5 (@Cash.Proof.epsL ℝ qq10 qq137)))) rfl
   have qq396 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq180 rfl
   have qq397 := Cash.Proof.mulL _ _ _ _ _ _ qq396 qq395 (@Cash.Proof.ajs ℝ qq10 qq140 qq139)
   have qq398 := @Cash.Proof.epsL ℝ qq10 (Cash.Proof.pre qq142 1 qq137)
   have qq399 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq398 (@Eq.refl Bool true)
   have qq400 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR ℝ _ qq142 _ qq137 qq138 1 (@Cash.Proof.preL ℝ _ qq11 _ qq137 qq137 5 (@Cash.Proof.epsL ℝ qq10 qq137))) rfl
   have qq401 := Cash.Proof.mulR _ _ _ _ _ _ qq397 (Cash.Proof.mulL _ _ _ _ _ _ qq399 qq400 qq271) (@Cash.Proof.aj ℝ _ _ qq144)
   have qq402 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq10 qq142)
   have qq403 := Cash.Proof.preB qq142 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq404 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq403 rfl
   have qq405 := Cash.Proof.preB qq142 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq406 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq405 rfl
   have qq407 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq402 qq404) qq406
   have qq408 := Cash.Proof.preB qq142 _ _ _ 4 1 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq409 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq408 rfl
   have qq410 := Cash.Proof.powSucc _ _ _ _ _ qq407 (@Cash.Proof.normAtom ℝ qq10 qq142) qq409
   have qq411 := Cash.Proof.normAdd _ qq8 _ _ _ (Cash.Proof.normMul _ _ _ _ _ qq387 qq394 qq401) qq410 (@Cash.Proof.left0 ℝ _ _ qq144 qq147 _ qq148 (@Cash.Proof.left1 ℝ _ qq139 qq140 qq147 _ _
     (@Cash.Proof.aj ℝ qq10 qq140 qq147) qq267) qq273)
   have qq412 := @Cash.Proof.ajs ℝ qq10 qq140 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq142 1 Cash.Proof.eps))
   have qq413 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq142 1 Cash.Proof.eps)) qq140) qq147
   have qq414 := @Cash.Proof.aj ℝ qq10 qq139 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq142 1 Cash.Proof.eps)) qq140) qq147)
   have qq415 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq412 qq413) qq414
   have qq416 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq142 1 qq138)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq5 1 qq268))
   have qq417 := @Cash.Proof.aj ℝ qq10 qq143 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq5 1 qq268)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq142 1 qq138)))
   have qq418 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node qq139 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq142 1 Cash.Proof.eps)) qq140) qq147)) (Cash.Proof.node qq143 (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 1, 0⟩ (Cash.Proof.pre qq5 1 qq268)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq142 1 qq138))))
   have qq419 := Cash.Proof.both _ _ _ _ _ _ _ qq415 (Cash.Proof.left1 _ _ _ _ _ qq416 qq417) qq418
   have qq420 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq5 1 qq268) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq421 := Cash.Proof.both _ _ _ _ _ _ _ qq363 qq420 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq422 := Cash.Proof.normNeg (Inv.Scale.dust qq3 + qq5 / qq135) _ _ qq388 qq421
   have qq424 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq278
   let qq425 := Cash.Proof.pre (Cash.L.Lg qq278) 1 Cash.Proof.eps
   have qq426 := @Cash.Proof.cLeaf ℝ qq10 qq425 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq427 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq149)
   have qq428 := @Cash.Proof.cLeaf ℝ qq10 qq425 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq429 := @Cash.Proof.cLeaf ℝ qq10 qq149 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq430 := Cash.Proof.both _ _ _ _ _ _ _ qq428 qq429 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   let qq431 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq425
   have qq432 := @Cash.L.topD ℝ qq10 (Cash.Proof.node qq431 qq150)
   have qq438 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq10 qq141))
   let qq447 : ℝ := Nat.cast qq2.N
   let qq448 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq447 10000 Cash.Proof.eps)
   let qq450 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq447 5000 Cash.Proof.eps)
   let qq452 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq447 2500 Cash.Proof.eps)
   let qq454 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq447 1250 Cash.Proof.eps)
   let qq456 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq447 625 Cash.Proof.eps)
   let qq458 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq447 624 Cash.Proof.eps)
   let qq460 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq447 312 Cash.Proof.eps)
   let qq462 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq447 156 Cash.Proof.eps)
   let qq465 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq447 39 Cash.Proof.eps)
   let qq467 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq447 38 Cash.Proof.eps)
   let qq469 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq447 19 Cash.Proof.eps)
   let qq471 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq447 18 Cash.Proof.eps)
   let qq473 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq447 9 Cash.Proof.eps)
   let qq475 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq447 8 Cash.Proof.eps)
   let qq477 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq447 4 Cash.Proof.eps)
   let qq479 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq447 2 Cash.Proof.eps)
   let qq481 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq447 1 Cash.Proof.eps)
   have qq482 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq481
   let qq484 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 10000 Cash.Proof.eps)
   let qq487 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 2500 Cash.Proof.eps)
   let qq489 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 1250 Cash.Proof.eps)
   let qq491 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 625 Cash.Proof.eps)
   let qq493 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 624 Cash.Proof.eps)
   let qq495 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 312 Cash.Proof.eps)
   let qq498 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 78 Cash.Proof.eps)
   let qq500 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 39 Cash.Proof.eps)
   let qq502 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 38 Cash.Proof.eps)
   let qq504 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 19 Cash.Proof.eps)
   let qq506 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 18 Cash.Proof.eps)
   let qq508 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 9 Cash.Proof.eps)
   let qq510 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 8 Cash.Proof.eps)
   let qq512 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 4 Cash.Proof.eps)
   let qq514 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 2 Cash.Proof.eps)
   let qq517 := qq3.L
   let qq518 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq517 32 Cash.Proof.eps)
   let qq520 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq517 16 Cash.Proof.eps)
   let qq523 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq517 4 Cash.Proof.eps)
   let qq525 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq517 2 Cash.Proof.eps)
   let qq527 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq517 1 Cash.Proof.eps)
   have qq528 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq527
   have qq529 := Cash.Proof.left0 _ _ _ _ _ qq45 (@Cash.Proof.azl ℝ qq10 qq527)
   have qq530 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq517 _ qq527 _ _ (@Cash.Proof.normAtom ℝ _ qq517) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normNat ℝ _ 1000000) qq56) (@Cash.Proof.ajs ℝ _ qq527 _))
     (And.left (Dial.pay qq2))
   have qq531 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq517 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq532 := Cash.Proof.both _ _ _ _ _ _ _ qq45 qq531 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq533 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre qq517 1 Cash.Proof.eps)
   have qq534 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) qq533 (@Eq.refl Bool true)
   have qq535 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ (Cash.Proof.pre qq517 1 Cash.Proof.eps))
   have qq536 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq10 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq63 qq534 qq535) (Cash.L.negD _ _ 5 qq532 (Cash.L.packD _ _ qq530))
   have qq537 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq517 1 Cash.Proof.eps) (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
   have qq538 := Cash.Proof.both _ _ _ _ _ _ _ qq68 qq537 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq539 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq527
   have qq540 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) qq533 rfl
   have qq541 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ qq10 (⟨1000000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq71 qq540 qq539) (Cash.L.negD _ _ _ qq538 qq536)
   have qq543 := fun (qq526 : Cash.L.D qq527 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq528 qq44 qq529 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ qq77 (@Cash.Proof.azr ℝ _ _)) _ _ _ _ qq526 qq49 qq541 (@Cash.L.topD ℝ _ _) rfl
   have qq544 := Cash.Proof.preB qq517 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq545 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq544 rfl
   have qq547 := fun (qq524 : Cash.L.D qq525 6) => Cash.L.Product.conflict _ _ _ qq545 _ _ _ (Cash.L.refute _ _ qq543) (Cash.L.refute _ _ qq543) qq524 (@Eq.refl Bool true)
   have qq548 := Cash.Proof.preB qq517 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq549 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq548 rfl
   have qq551 := fun (qq522 : Cash.L.D qq523 6) => Cash.L.Product.conflict _ _ _ qq549 _ _ _ (Cash.L.refute _ _ qq547) (Cash.L.refute _ _ qq547) qq522 (@Eq.refl Bool true)
   have qq552 := Cash.Proof.preB qq517 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq553 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq552 rfl
   have qq555 := fun (qq521 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq517 8 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ qq553 _ _ _ (Cash.L.refute _ _ qq551) (Cash.L.refute _ _ qq551) qq521 (@Eq.refl Bool true)
   have qq556 := Cash.Proof.preB qq517 _ _ _ 8 8 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq557 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq556 rfl
   have qq559 := fun (qq519 : Cash.L.D qq520 6) => Cash.L.Product.conflict _ _ _ qq557 _ _ _ (Cash.L.refute _ _ qq555) (Cash.L.refute _ _ qq555) qq519 (@Eq.refl Bool true)
   have qq560 := Cash.Proof.preB qq517 _ _ _ 16 16 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq561 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq560 rfl
   have qq563 := fun (qq516 : Cash.L.D qq518 6) => Cash.L.Product.conflict _ _ _ qq561 _ _ _ (Cash.L.refute _ _ qq559) (Cash.L.refute _ _ qq559) qq516 (@Eq.refl Bool true)
   have qq564 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq10 qq517)
   have qq565 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq564 qq545) qq549
   have qq566 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq565 qq553) qq557
   have qq567 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq517 32 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq568 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ qq566 qq561) qq567
   have qq569 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq10 qq7) qq568 (@Cash.Proof.ajs ℝ _ _ _)
   have qq570 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq569 (And.left (And.right (Dial.pay qq2)))
   have qq571 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq517 32 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq572 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq7 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq573 := Cash.Proof.both _ _ _ _ _ _ _ qq571 qq572 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq574 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq518
   have qq575 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq10 qq7) (@Cash.Proof.normAtom ℝ _ _)
   have qq576 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq7 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq577 := Cash.Proof.left1 _ _ _ _ _ qq576 (@Cash.Proof.azr ℝ qq10 qq518)
   have qq578 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq579 := Cash.Proof.pre (Cash.L.Lg qq518) 1 Cash.Proof.eps
   have qq580 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq579)
   have qq581 := @Cash.Proof.cLeaf ℝ qq10 qq579 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq582 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq583 := Cash.Proof.both _ _ _ _ _ _ _ qq582 qq581 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   let qq584 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)
   let qq585 := Cash.Proof.node qq584 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq579)
   have qq586 := Cash.L.negD _ _ _ qq583 (@Cash.L.topD ℝ qq10 qq585)
   have qq588 := fun (qq515 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 1 Cash.Proof.eps)) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq574 qq575 qq577 (Cash.Proof.left0 _ _ _ _ _ qq578 qq580) _ _ 6 7
     (Cash.L.refute _ _ qq563) qq515 (Cash.L.negD _ _ 5 qq573 (Cash.L.packD _ _ qq570)) qq586 (@Eq.refl Bool true)
   have qq590 := fun (qq513 : Cash.L.D qq514 6) => Cash.L.Product.conflict _ _ _ qq291 _ _ _ (Cash.L.refute _ _ qq588) (Cash.L.refute _ _ qq588) qq513 rfl
   have qq592 := fun (qq511 : Cash.L.D qq512 6) => Cash.L.Product.conflict _ _ _ qq293 _ _ _ (Cash.L.refute _ _ qq590) (Cash.L.refute _ _ qq590) qq511 rfl
   have qq594 := fun (qq509 : Cash.L.D qq510 6) => Cash.L.Product.conflict _ _ _ qq296 _ _ _ (Cash.L.refute _ _ qq592) (Cash.L.refute _ _ qq592) qq509 rfl
   have qq595 := Cash.Proof.preB qq7 _ _ _ 8 1 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq596 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq595 rfl
   have qq598 := fun (qq507 : Cash.L.D qq508 6) => Cash.L.Product.conflict _ _ _ qq596 _ _ _ (Cash.L.refute _ _ qq594) (Cash.L.refute _ _ qq588) qq507 (@Eq.refl Bool true)
   have qq599 := Cash.Proof.preB qq7 _ _ _ 9 9 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq600 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq599 rfl
   have qq602 := fun (qq505 : Cash.L.D qq506 6) => Cash.L.Product.conflict _ _ _ qq600 _ _ _ (Cash.L.refute _ _ qq598) (Cash.L.refute _ _ qq598) qq505 (@Eq.refl Bool true)
   have qq603 := Cash.Proof.preB qq7 _ _ _ 18 1 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq604 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq603 rfl
   have qq606 := fun (qq503 : Cash.L.D qq504 6) => Cash.L.Product.conflict _ _ _ qq604 _ _ _ (Cash.L.refute _ _ qq602) (Cash.L.refute _ _ qq588) qq503 (@Eq.refl Bool true)
   have qq607 := Cash.Proof.preB qq7 _ _ _ 19 19 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq608 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq607 rfl
   have qq610 := fun (qq501 : Cash.L.D qq502 6) => Cash.L.Product.conflict _ _ _ qq608 _ _ _ (Cash.L.refute _ _ qq606) (Cash.L.refute _ _ qq606) qq501 (@Eq.refl Bool true)
   have qq611 := Cash.Proof.preB qq7 _ _ _ 38 1 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq612 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq611 rfl
   have qq614 := fun (qq499 : Cash.L.D qq500 6) => Cash.L.Product.conflict _ _ _ qq612 _ _ _ (Cash.L.refute _ _ qq610) (Cash.L.refute _ _ qq588) qq499 (@Eq.refl Bool true)
   have qq615 := Cash.Proof.preB qq7 _ _ _ 39 39 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq616 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq615 rfl
   have qq618 := fun (qq497 : Cash.L.D qq498 6) => Cash.L.Product.conflict _ _ _ qq616 _ _ _ (Cash.L.refute _ _ qq614) (Cash.L.refute _ _ qq614) qq497 (@Eq.refl Bool true)
   have qq619 := Cash.Proof.preB qq7 _ _ _ 78 78 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq620 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq619 rfl
   have qq622 := fun (qq496 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 156 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ qq620 _ _ _ (Cash.L.refute _ _ qq618) (Cash.L.refute _ _ qq618) qq496 (@Eq.refl Bool true)
   have qq623 := Cash.Proof.preB qq7 _ _ _ 156 156 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq624 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq623 rfl
   have qq626 := fun (qq494 : Cash.L.D qq495 6) => Cash.L.Product.conflict _ _ _ qq624 _ _ _ (Cash.L.refute _ _ qq622) (Cash.L.refute _ _ qq622) qq494 (@Eq.refl Bool true)
   have qq627 := Cash.Proof.preB qq7 _ _ _ 312 312 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq628 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq627 rfl
   have qq630 := fun (qq492 : Cash.L.D qq493 6) => Cash.L.Product.conflict _ _ _ qq628 _ _ _ (Cash.L.refute _ _ qq626) (Cash.L.refute _ _ qq626) qq492 (@Eq.refl Bool true)
   have qq631 := Cash.Proof.preB qq7 _ _ _ 624 1 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq632 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq631 rfl
   have qq634 := fun (qq490 : Cash.L.D qq491 6) => Cash.L.Product.conflict _ _ _ qq632 _ _ _ (Cash.L.refute _ _ qq630) (Cash.L.refute _ _ qq588) qq490 (@Eq.refl Bool true)
   have qq635 := Cash.Proof.preB qq7 _ _ _ 625 625 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq636 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq635 rfl
   have qq638 := fun (qq488 : Cash.L.D qq489 6) => Cash.L.Product.conflict _ _ _ qq636 _ _ _ (Cash.L.refute _ _ qq634) (Cash.L.refute _ _ qq634) qq488 (@Eq.refl Bool true)
   have qq639 := Cash.Proof.preB qq7 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq640 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq639 rfl
   have qq642 := fun (qq486 : Cash.L.D qq487 6) => Cash.L.Product.conflict _ _ _ qq640 _ _ _ (Cash.L.refute _ _ qq638) (Cash.L.refute _ _ qq638) qq486 (@Eq.refl Bool true)
   have qq643 := Cash.Proof.preB qq7 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq644 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq643 rfl
   have qq646 := fun (qq485 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 5000 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ qq644 _ _ _ (Cash.L.refute _ _ qq642) (Cash.L.refute _ _ qq642) qq485 (@Eq.refl Bool true)
   have qq647 := Cash.Proof.preB qq7 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq648 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq647 rfl
   have qq650 := fun (qq483 : Cash.L.D qq484 6) => Cash.L.Product.conflict _ _ _ qq648 _ _ _ (Cash.L.refute _ _ qq646) (Cash.L.refute _ _ qq646) qq483 (@Eq.refl Bool true)
   have qq651 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.powSucc ℝ _ qq7 18 qq506 _ qq504 (@Cash.Proof.powDouble ℝ _ qq7 9 qq508 qq506 (@Cash.Proof.powSucc ℝ _ qq7 8 qq510 _ qq508 (Cash.Proof.powDouble _ _ _ _ qq294 qq296)
     (@Cash.Proof.normAtom ℝ qq10 qq7) qq596) qq600) (@Cash.Proof.normAtom ℝ qq10 qq7) qq604) qq608
   have qq652 := Cash.Proof.powSucc _ _ _ _ _ qq651 (@Cash.Proof.normAtom ℝ qq10 qq7) qq612
   have qq653 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq652 qq616) qq620
   have qq654 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq653 qq624) qq628
   have qq655 := Cash.Proof.powSucc _ _ _ _ _ qq654 (@Cash.Proof.normAtom ℝ qq10 qq7) qq632
   have qq656 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq655 qq636) qq640
   have qq657 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq656 qq644) qq648
   have qq658 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq7 10000 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq659 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq10 qq447) (Cash.Proof.normNeg _ _ _ qq657 qq658) (@Cash.Proof.ajs ℝ _ qq481 _)
   have qq660 := And.left (And.right (And.right (And.right (Dial.pay qq2))))
   have qq661 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq659 qq660
   have qq662 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq7 10000 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq663 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq447 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq664 := Cash.Proof.both _ _ _ _ _ _ _ qq662 qq663 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq665 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq447 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq666 := Cash.Proof.both _ _ _ _ _ _ _ qq658 qq665 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq667 := Cash.L.negD _ _ 6 qq666 (Cash.L.negD _ _ 5 qq664 (Cash.L.packD _ _ qq661))
   have qq668 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq484
   have qq669 := Cash.Proof.left0 _ _ _ _ _ qq662 (@Cash.Proof.azl ℝ qq10 qq481)
   let qq670 := Cash.Proof.pre (Cash.L.Lg qq484) 1 Cash.Proof.eps
   have qq671 := @Cash.Proof.cLeaf ℝ qq10 qq670 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq672 := Cash.Proof.pre (Cash.L.Lg qq481) 1 Cash.Proof.eps
   let qq673 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq672
   have qq674 := Cash.Proof.left0 _ _ _ _ _ qq671 (@Cash.Proof.azl ℝ qq10 qq673)
   have qq675 := @Cash.Proof.cLeaf ℝ qq10 qq670 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq676 := @Cash.Proof.cLeaf ℝ qq10 qq672 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq677 := Cash.Proof.both _ _ _ _ _ _ _ qq675 qq676 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   let qq678 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq672
   have qq679 := @Cash.L.topD ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq670) qq678)
   have qq681 := fun (qq480 : Cash.L.D qq481 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq482 qq668 qq669 qq674 _ _ 5 7 qq480 (Cash.L.refute _ _ qq650) qq667 (Cash.L.negD _ _ _ qq677 qq679) (@Eq.refl Bool true)
   have qq682 := Cash.Proof.preB qq447 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq683 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq682 rfl
   have qq685 := fun (qq478 : Cash.L.D qq479 6) => Cash.L.Product.conflict _ _ _ qq683 _ _ _ (Cash.L.refute _ _ qq681) (Cash.L.refute _ _ qq681) qq478 (@Eq.refl Bool true)
   have qq686 := Cash.Proof.preB qq447 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq687 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq686 rfl
   have qq689 := fun (qq476 : Cash.L.D qq477 6) => Cash.L.Product.conflict _ _ _ qq687 _ _ _ (Cash.L.refute _ _ qq685) (Cash.L.refute _ _ qq685) qq476 (@Eq.refl Bool true)
   have qq690 := Cash.Proof.preB qq447 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq691 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq690 rfl
   have qq693 := fun (qq474 : Cash.L.D qq475 6) => Cash.L.Product.conflict _ _ _ qq691 _ _ _ (Cash.L.refute _ _ qq689) (Cash.L.refute _ _ qq689) qq474 (@Eq.refl Bool true)
   have qq694 := Cash.Proof.preB qq447 _ _ _ 8 1 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq695 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq694 rfl
   have qq697 := fun (qq472 : Cash.L.D qq473 6) => Cash.L.Product.conflict _ _ _ qq695 _ _ _ (Cash.L.refute _ _ qq693) (Cash.L.refute _ _ qq681) qq472 (@Eq.refl Bool true)
   have qq698 := Cash.Proof.preB qq447 _ _ _ 9 9 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq699 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq698 rfl
   have qq701 := fun (qq470 : Cash.L.D qq471 6) => Cash.L.Product.conflict _ _ _ qq699 _ _ _ (Cash.L.refute _ _ qq697) (Cash.L.refute _ _ qq697) qq470 (@Eq.refl Bool true)
   have qq702 := Cash.Proof.preB qq447 _ _ _ 18 1 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq703 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq702 rfl
   have qq705 := fun (qq468 : Cash.L.D qq469 6) => Cash.L.Product.conflict _ _ _ qq703 _ _ _ (Cash.L.refute _ _ qq701) (Cash.L.refute _ _ qq681) qq468 (@Eq.refl Bool true)
   have qq706 := Cash.Proof.preB qq447 _ _ _ 19 19 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq707 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq706 rfl
   have qq709 := fun (qq466 : Cash.L.D qq467 6) => Cash.L.Product.conflict _ _ _ qq707 _ _ _ (Cash.L.refute _ _ qq705) (Cash.L.refute _ _ qq705) qq466 (@Eq.refl Bool true)
   have qq710 := Cash.Proof.preB qq447 _ _ _ 38 1 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq711 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq710 rfl
   have qq713 := fun (qq464 : Cash.L.D qq465 6) => Cash.L.Product.conflict _ _ _ qq711 _ _ _ (Cash.L.refute _ _ qq709) (Cash.L.refute _ _ qq681) qq464 (@Eq.refl Bool true)
   have qq714 := Cash.Proof.preB qq447 _ _ _ 39 39 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq715 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq714 rfl
   have qq717 := fun (qq463 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq447 78 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ qq715 _ _ _ (Cash.L.refute _ _ qq713) (Cash.L.refute _ _ qq713) qq463 (@Eq.refl Bool true)
   have qq718 := Cash.Proof.preB qq447 _ _ _ 78 78 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq719 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq718 rfl
   have qq721 := fun (qq461 : Cash.L.D qq462 6) => Cash.L.Product.conflict _ _ _ qq719 _ _ _ (Cash.L.refute _ _ qq717) (Cash.L.refute _ _ qq717) qq461 (@Eq.refl Bool true)
   have qq722 := Cash.Proof.preB qq447 _ _ _ 156 156 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq723 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq722 rfl
   have qq725 := fun (qq459 : Cash.L.D qq460 6) => Cash.L.Product.conflict _ _ _ qq723 _ _ _ (Cash.L.refute _ _ qq721) (Cash.L.refute _ _ qq721) qq459 (@Eq.refl Bool true)
   have qq726 := Cash.Proof.preB qq447 _ _ _ 312 312 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq727 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq726 rfl
   have qq729 := fun (qq457 : Cash.L.D qq458 6) => Cash.L.Product.conflict _ _ _ qq727 _ _ _ (Cash.L.refute _ _ qq725) (Cash.L.refute _ _ qq725) qq457 (@Eq.refl Bool true)
   have qq730 := Cash.Proof.preB qq447 _ _ _ 624 1 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq731 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq730 rfl
   have qq733 := fun (qq455 : Cash.L.D qq456 6) => Cash.L.Product.conflict _ _ _ qq731 _ _ _ (Cash.L.refute _ _ qq729) (Cash.L.refute _ _ qq681) qq455 (@Eq.refl Bool true)
   have qq734 := Cash.Proof.preB qq447 _ _ _ 625 625 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq735 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq734 rfl
   have qq737 := fun (qq453 : Cash.L.D qq454 6) => Cash.L.Product.conflict _ _ _ qq735 _ _ _ (Cash.L.refute _ _ qq733) (Cash.L.refute _ _ qq733) qq453 (@Eq.refl Bool true)
   have qq738 := Cash.Proof.preB qq447 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq739 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq738 rfl
   have qq741 := fun (qq451 : Cash.L.D qq452 6) => Cash.L.Product.conflict _ _ _ qq739 _ _ _ (Cash.L.refute _ _ qq737) (Cash.L.refute _ _ qq737) qq451 (@Eq.refl Bool true)
   have qq742 := Cash.Proof.preB qq447 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq743 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq742 rfl
   have qq745 := fun (qq449 : Cash.L.D qq450 6) => Cash.L.Product.conflict _ _ _ qq743 _ _ _ (Cash.L.refute _ _ qq741) (Cash.L.refute _ _ qq741) qq449 (@Eq.refl Bool true)
   have qq746 := Cash.Proof.preB qq447 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq747 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq746 rfl
   have qq749 := fun (qq446 : Cash.L.D qq448 6) => Cash.L.Product.conflict _ _ _ qq747 _ _ _ (Cash.L.refute _ _ qq745) (Cash.L.refute _ _ qq745) qq446 (@Eq.refl Bool true)
   have qq750 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq10 qq447)
   have qq751 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq750 qq683) qq687
   have qq752 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq751 qq691) (@Cash.Proof.normAtom ℝ qq10 qq447) qq695
   have qq753 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq752 qq699) (@Cash.Proof.normAtom ℝ qq10 qq447) qq703
   have qq754 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq753 qq707) (@Cash.Proof.normAtom ℝ qq10 qq447) qq711
   have qq755 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq754 qq715) qq719
   have qq756 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq755 qq723) qq727
   have qq757 := Cash.Proof.powSucc _ _ _ _ _ qq756 (@Cash.Proof.normAtom ℝ qq10 qq447) qq731
   have qq758 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq757 qq735) qq739
   have qq759 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq758 qq743) qq747
   have qq760 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq447 10000 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq761 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq10 (Nat.cast qq331)) (Cash.Proof.normNeg _ _ _ qq759 qq760) (@Cash.Proof.ajs ℝ _ qq341 _)
   have qq762 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq761 (And.left qq333)
   have qq763 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq447 10000 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq764 := Cash.Proof.both _ _ _ _ _ _ _ qq763 qq334 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq765 := Cash.Proof.both _ _ _ _ _ _ _ qq760 qq339 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq766 := Cash.L.negD _ _ 6 qq765 (Cash.L.negD _ _ 5 qq764 (Cash.L.packD _ _ qq762))
   have qq767 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq448
   have qq768 := Cash.Proof.left0 _ _ _ _ _ qq763 (@Cash.Proof.azl ℝ qq10 qq341)
   let qq769 := Cash.Proof.pre (Cash.L.Lg qq448) 1 Cash.Proof.eps
   have qq770 := @Cash.Proof.cLeaf ℝ qq10 qq769 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq771 := @Cash.Proof.cLeaf ℝ qq10 qq769 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq772 := Cash.Proof.both _ _ _ _ _ _ _ qq771 qq349 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq773 := @Cash.L.topD ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq769) qq353)
   have qq775 := fun (qq445 : Cash.L.D qq341 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq342 qq767 qq768 (Cash.Proof.left0 _ _ _ _ _ qq770 qq348) _ _ 5 7 qq445 (Cash.L.refute _ _ qq749) qq766 (Cash.L.negD _ _ _ qq772 qq773)
     (@Eq.refl Bool true)
   have qq777 := fun (qq444 : Cash.L.D qq330 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq342 qq343 qq345 (Cash.Proof.left0 _ _ _ _ _ qq346 qq348) _ _ 6 7 (Cash.L.refute _ _ qq775) qq444 (Cash.L.negD _ _ 5 qq340
     (Cash.L.packD _ _ qq338)) qq355 rfl
   have qq778 := Cash.L.negD _ _ _ qq324 (Cash.L.refute _ _ qq777)
   have qq781 := fun (qq443 : qq141 ≤ 0) => have qq779 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq327 qq443 :); have qq780 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ qq779) qq778 :); (Cash.L.botD _ qq780 :)
   have qq782 := fun (qq437 : Cash.L.D qq276 6) => have qq442 := (fun (qq439 : 0 < qq141⁻¹) => have qq440 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq319 qq439 :); have qq441 := (Cash.L.intersect _ 1 _
     (Cash.L.packD _ _ qq440) qq437 :); (Cash.L.botD _ qq441 :) :); (Or.elim (And.left qq438) qq442 qq781 :)
   have qq783 := Cash.L.negD _ _ _ qq363 (Cash.L.refute _ _ qq782)
   have qq785 := fun (qq436 : Cash.L.D qq278 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq279 qq365 qq366 (Cash.Proof.left0 _ _ _ _ _ qq368 qq369) _ 2 _ 7 (Cash.L.refute _ _ qq315) qq783 qq436 (Cash.L.negD _ _ _ qq372 qq374) rfl
   have qq790 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq456
   have qq791 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq454
   have qq792 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq793 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq794 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq454) 1 Cash.Proof.eps))
   have qq795 := Cash.L.sqLinked _ _ _ _ _ _ qq790 qq791 qq735 qq792 (Cash.Proof.left1 _ _ _ _ _ qq793 qq794)
   have qq796 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq454) 1 Cash.Proof.eps)
   have qq797 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) qq796 (@Eq.refl Bool true)
   have qq798 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps)
   have qq799 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨32, 0, 0⟩) (⟨0, 64, 0⟩) qq798 (@Eq.refl Bool true)
   have qq800 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq454) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps))
   have qq801 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq795)) (Cash.Proof.mulL _ _ _ _ _ _ qq797 qq799 qq800)
   have qq803 := @Cash.Proof.hpos ℝ qq10 (⟨32686543929709909808843365, 0, 83332⟩) rfl
   have qq804 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32686543929709909808843365, 0, 83332⟩) (⟨32686543929709909808843365, 0, 83332⟩) (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps) rfl
   have qq805 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨32686543929709909808843365, 0, 83332⟩) (⟨0, 47156714188958783500000000, 83332⟩) qq98 rfl
   have qq806 := Cash.Proof.mulL _ _ _ _ _ _ qq804 qq805 (@Cash.Proof.aj ℝ _ _ _)
   have qq807 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨32686543929709909808843365, 0, 83332⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq425) (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq454) 1 Cash.Proof.eps)))
   have qq808 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 47156714188958783500000000, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq149))
   have qq809 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨32686543929709909808843365, 0, 83332⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq425) (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq454) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 47156714188958783500000000, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq149)))
   have qq811 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq462
   have qq812 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq447 78 Cash.Proof.eps))
   have qq813 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq447 78 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq814 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq447 78 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq815 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq462) 1 Cash.Proof.eps))
   have qq816 := Cash.L.sqLinked _ _ _ _ _ _ qq812 qq811 qq719 qq813 (Cash.Proof.left1 _ _ _ _ _ qq814 qq815)
   have qq817 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq462) 1 Cash.Proof.eps)
   have qq818 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256, 0, 0⟩) (⟨256, 0, 0⟩) qq817 (@Eq.refl Bool true)
   have qq819 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq447 78 Cash.Proof.eps))) 1 Cash.Proof.eps)
   have qq820 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨256, 0, 0⟩) (⟨0, 512, 0⟩) qq819 (@Eq.refl Bool true)
   have qq821 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq462) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 512, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq447 78 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq822 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq816)) (Cash.Proof.mulL _ _ _ _ _ _ qq818 qq820 qq821)
   have qq824 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq495
   have qq825 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 156 Cash.Proof.eps))
   have qq826 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 156 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq827 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 156 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq828 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq495) 1 Cash.Proof.eps))
   have qq829 := Cash.L.sqLinked _ _ _ _ _ _ qq825 qq824 qq624 qq826 (Cash.Proof.left1 _ _ _ _ _ qq827 qq828)
   have qq830 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq495) 1 Cash.Proof.eps)
   have qq831 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1280000, 0, 0⟩) (⟨1280000, 0, 0⟩) qq830 (@Eq.refl Bool true)
   have qq832 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 156 Cash.Proof.eps))) 1 Cash.Proof.eps)
   have qq833 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1280000, 0, 0⟩) (⟨0, 2560000, 0⟩) qq832 (@Eq.refl Bool true)
   have qq834 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨1280000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq495) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq7 156 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq835 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq829)) (Cash.Proof.mulL _ _ _ _ _ _ qq831 qq833 qq834)
   let qq837 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq473) 1 Cash.Proof.eps)
   let qq838 := Cash.Proof.node qq837 (Cash.Proof.node qq678 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq475) 1 Cash.Proof.eps)))
   have qq839 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq475
   have qq840 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq473
   have qq841 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq475) 1 Cash.Proof.eps)) qq673
   have qq842 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq475) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq843 := Cash.Proof.both _ _ _ _ _ _ _ qq676 qq842 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq844 := Cash.Proof.left1 _ _ _ _ _ qq843 (@Cash.Proof.azr ℝ qq10 qq837)
   have qq845 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq839 qq482 qq840 qq695 qq841 qq844
   have qq846 := @Cash.L.weaken ℝ _ qq473 1 3 rfl (Cash.L.refute _ _ qq697)
   have qq847 := fun (qq836 : Cash.L.D qq838 3) => Cash.L.orClash _ _ _ _ qq845 qq846 qq836
   have qq848 := @Cash.L.unpackD ℝ qq10 qq838 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq847)
   have qq849 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq473) 1 Cash.Proof.eps)
   have qq850 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4096, 0, 0⟩) (⟨4096, 0, 0⟩) qq849 (@Eq.refl Bool true)
   have qq851 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4096, 0, 0⟩) (⟨0, 4096, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq672) rfl
   have qq852 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq475) 1 Cash.Proof.eps)
   have qq853 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4096, 0, 0⟩) (⟨0, 4096, 0⟩) qq852 (@Eq.refl Bool true)
   have qq854 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 4096, 0⟩ qq672) (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq475) 1 Cash.Proof.eps))
   have qq855 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq473) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4096, 0⟩ qq672) (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq475) 1 Cash.Proof.eps)))
   have qq856 := Cash.Proof.mulL _ _ _ _ _ _ qq850 (Cash.Proof.mulL _ _ _ _ _ _ qq851 qq853 qq854) qq855
   have qq857 := Cash.Proof.hadd _ _ _ _ _ qq835 (Cash.Proof.heqMul _ _ _ qq848 qq856) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ _ _))
   have qq858 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨32686543929709909808843365, 0, 83332⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq425) (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq454) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq462) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨1280000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq495) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq473) 1 Cash.Proof.eps)))
   have qq859 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨32686543929709909808843365, 0, 83332⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq425) (Cash.Proof.leaf ⟨32, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq454) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq462) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨1280000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq495) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq473) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 512, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq447 78 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq860 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨0, 47156714188958783500000000, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 4096, 0⟩ qq672)
   have qq861 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4096, 0⟩ qq672) (Cash.Proof.leaf ⟨0, 47156714188958783500000000, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq475) 1 Cash.Proof.eps)))
   have qq862 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4096, 0⟩ qq672) (Cash.Proof.leaf ⟨0, 47156714188958783500000000, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨0, 4096, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq475) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq149))
   have qq863 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq860 qq861) qq862
   have qq864 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨32686543929709909808843365, 0, 83332⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq425)
     (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq454) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq462) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨1280000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq495) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq473) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 512, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq447 78 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4096, 0⟩ qq672) (Cash.Proof.leaf ⟨0, 47156714188958783500000000, 83332⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 156 Cash.Proof.eps))) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq475) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq149)))
   have qq865 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq858 qq859) qq863 qq864
   have qq867 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq525
   have qq868 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq869 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq870 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps))
   have qq871 := Cash.L.sqLinked _ _ _ _ _ _ qq528 qq867 qq545 qq868 (Cash.Proof.left1 _ _ _ _ _ qq869 qq870)
   have qq872 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps)
   have qq873 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6400000000, 0, 0⟩) (⟨6400000000, 0, 0⟩) qq872 (@Eq.refl Bool true)
   have qq874 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)
   have qq875 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨6400000000, 0, 0⟩) (⟨0, 12800000000, 0⟩) qq874 (@Eq.refl Bool true)
   have qq876 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨6400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 12800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps))
   have qq877 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq871)) (Cash.Proof.mulL _ _ _ _ _ _ qq873 qq875 qq876)
   have qq879 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq471
   have qq880 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq473) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq881 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq473) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let qq882 := Cash.Proof.pre (Cash.L.Lg qq471) 1 Cash.Proof.eps
   have qq883 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq882)
   have qq884 := Cash.L.sqLinked _ _ _ _ _ _ qq840 qq879 qq699 qq880 (Cash.Proof.left0 _ _ _ _ _ qq881 qq883)
   have qq885 := @Cash.Proof.cLeaf ℝ qq10 qq882 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq886 := Cash.Proof.both _ _ _ _ _ _ _ qq881 qq885 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq887 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq10 qq882) rfl
   have qq888 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq849 rfl
   have qq889 := @Cash.Proof.aj ℝ qq10 qq837 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq882)
   have qq890 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq10 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq888 qq887 qq889) (Cash.L.negD _ _ 4 qq886 (Cash.L.packD _ _ qq884))
   have qq891 := @Cash.L.unpackD ℝ qq10 (Cash.Proof.node qq837 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq882)) Cash.Proof.Kind.eq qq890
   have qq892 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4096, 0⟩) (⟨2048, 0, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq882) rfl
   have qq893 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4096, 0⟩) (⟨0, 4096, 0⟩) qq849 rfl
   have qq894 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq473) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2048, 0, 0⟩ qq882)
   have qq895 := Cash.Proof.heqMul _ _ _ qq891 (Cash.Proof.mulL _ _ _ _ _ _ qq893 qq892 qq894)
   have qq896 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normNeg ℝ _ _ qq352 _ (@Cash.Proof.normAtom ℝ qq10 (Real.log qq141)) qq350) (@Cash.Proof.normNeg ℝ _ _ qq373 _
     (@Cash.Proof.normAtom ℝ _ _) qq370) (@Cash.Proof.ajs ℝ _ _ _)) (And.right (And.right (Cash.L.Rules.inv qq141)))
   have qq897 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ qq373 qq352 _ _ _ qq368 qq346 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)) (Cash.L.packD _ _ qq896)
   have qq898 := @Cash.L.unpackD ℝ qq10 (Cash.Proof.node qq373 qq352) Cash.Proof.Kind.eq qq897
   have qq899 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq367) rfl
   have qq900 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Real.log qq141) 1 Cash.Proof.eps)
   have qq901 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) qq900 (@Eq.refl Bool true)
   have qq902 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 4, 0⟩ qq367) (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Real.log qq141) 1 Cash.Proof.eps))
   have qq903 := Cash.Proof.heqMul _ _ _ qq898 (Cash.Proof.mulL _ _ _ _ _ _ qq899 qq901 qq902)
   have qq904 := Cash.Proof.hadd _ _ _ _ _ qq895 qq903 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   let qq906 : ℝ := Nat.cast qq3.l
   let qq907 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq906 32 Cash.Proof.eps)
   let qq908 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq907) 1 Cash.Proof.eps))
   have qq909 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq907
   let qq912 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq906 16 Cash.Proof.eps)
   let qq914 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq906 8 Cash.Proof.eps)
   let qq916 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq906 4 Cash.Proof.eps)
   let qq918 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq906 2 Cash.Proof.eps)
   let qq920 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq906 1 Cash.Proof.eps)
   have qq921 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq920
   have qq922 := @Cash.Proof.sendCmp ℝ qq10 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge qq4 qq3.l (Inv.Scale.J_le qq3)
   have qq923 := Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ qq906 qq11 qq920 _ _ (@Cash.Proof.normAtom ℝ _ qq906) (@Cash.Proof.normNeg ℝ _ qq11 qq27 _ (@Cash.Proof.normAtom ℝ qq10 qq11) qq61) (@Cash.Proof.ajs ℝ _ qq920 _)) qq922
   have qq924 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq11 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq925 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq906 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq926 := Cash.Proof.both _ _ _ _ _ _ _ qq924 qq925 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq927 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq906 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq928 := Cash.Proof.both _ _ _ _ _ _ _ qq61 qq927 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq929 := Cash.L.negD _ _ 6 qq928 (Cash.L.negD _ _ 5 qq926 (Cash.L.packD _ _ qq923))
   have qq930 := Cash.Proof.left0 _ _ _ _ _ qq924 (@Cash.Proof.azl ℝ qq10 qq920)
   have qq931 := @Cash.Proof.cLeaf ℝ qq10 qq78 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq932 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps)
   have qq933 := Cash.Proof.left1 _ _ _ _ _ qq931 (@Cash.Proof.azr ℝ qq10 qq932)
   let qq934 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq78
   let qq935 := Cash.Proof.node qq932 qq934
   have qq937 := fun (qq919 : Cash.L.D qq920 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq921 qq28 qq930 qq933 _ _ 5 _ qq919 (Cash.L.refute _ _ qq83) qq929 (@Cash.L.topD ℝ qq10 qq935) (@Eq.refl Bool true)
   have qq938 := Cash.Proof.preB qq906 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq939 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq938 rfl
   have qq941 := fun (qq917 : Cash.L.D qq918 6) => Cash.L.Product.conflict _ _ _ qq939 _ _ _ (Cash.L.refute _ _ qq937) (Cash.L.refute _ _ qq937) qq917 (@Eq.refl Bool true)
   have qq942 := Cash.Proof.preB qq906 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq943 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq942 rfl
   have qq945 := fun (qq915 : Cash.L.D qq916 6) => Cash.L.Product.conflict _ _ _ qq943 _ _ _ (Cash.L.refute _ _ qq941) (Cash.L.refute _ _ qq941) qq915 (@Eq.refl Bool true)
   have qq946 := Cash.Proof.preB qq906 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq947 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq946 rfl
   have qq949 := fun (qq913 : Cash.L.D qq914 6) => Cash.L.Product.conflict _ _ _ qq947 _ _ _ (Cash.L.refute _ _ qq945) (Cash.L.refute _ _ qq945) qq913 (@Eq.refl Bool true)
   have qq950 := Cash.Proof.preB qq906 _ _ _ 8 8 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq951 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq950 rfl
   have qq953 := fun (qq911 : Cash.L.D qq912 6) => Cash.L.Product.conflict _ _ _ qq951 _ _ _ (Cash.L.refute _ _ qq949) (Cash.L.refute _ _ qq949) qq911 (@Eq.refl Bool true)
   have qq954 := Cash.Proof.preB qq906 _ _ _ 16 16 (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps)
   have qq955 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq954 rfl
   have qq957 := fun (qq910 : Cash.L.D qq907 6) => Cash.L.Product.conflict _ _ _ qq955 _ _ _ (Cash.L.refute _ _ qq953) (Cash.L.refute _ _ qq953) qq910 (@Eq.refl Bool true)
   have qq958 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq10 qq906)
   have qq959 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq958 qq939) qq943
   have qq960 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq959 qq947) qq951
   have qq961 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq906 32 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq962 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ qq960 qq955) qq961
   have qq963 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq10 qq517) qq962 (@Cash.Proof.ajs ℝ _ qq527 _)
   have qq964 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq963 (Inv.Scale.l_le qq3)
   have qq965 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq906 32 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq966 := Cash.Proof.both _ _ _ _ _ _ _ qq965 qq531 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq967 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq517 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq968 := Cash.Proof.both _ _ _ _ _ _ _ qq961 qq967 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq969 := Cash.L.negD _ _ 6 qq968 (Cash.L.negD _ _ 5 qq966 (Cash.L.packD _ _ qq964))
   have qq970 := Cash.Proof.left0 _ _ _ _ _ qq965 (@Cash.Proof.azl ℝ qq10 qq527)
   have qq971 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq907) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq972 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps))
   have qq974 := fun (qq905 : Cash.L.D qq908 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq528 qq909 qq970 (Cash.Proof.left1 _ _ _ _ _ qq971 qq972) _ _ 5 _ (@Cash.L.topD ℝ qq10 qq527) (Cash.L.refute _ _ qq957) qq969 qq905
     (@Eq.refl Bool true)
   have qq975 := @Cash.L.unpackD ℝ qq10 qq908 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq974)
   have qq976 := @Cash.Proof.hpos ℝ qq10 (⟨12800000000, 0, 0⟩) rfl
   have qq977 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12800000000, 0, 0⟩) (⟨12800000000, 0, 0⟩) qq874 rfl
   have qq978 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq907) 1 Cash.Proof.eps)
   have qq979 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨12800000000, 0, 0⟩) (⟨0, 12800000000, 0⟩) qq978 (@Eq.refl Bool true)
   have qq980 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨12800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 12800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq907) 1 Cash.Proof.eps))
   have qq981 := Cash.Proof.hmul _ _ _ _ _ qq975 qq976 (Cash.Proof.mulL _ _ _ _ _ _ qq977 qq979 qq980)
   have qq982 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq520
   have qq983 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq517 8 Cash.Proof.eps))
   have qq984 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq517 8 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq985 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq517 8 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq986 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps))
   have qq987 := Cash.L.sqLinked _ _ _ _ _ _ qq983 qq982 qq557 qq984 (Cash.Proof.left1 _ _ _ _ _ qq985 qq986)
   have qq988 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)
   have qq989 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨800000000, 0, 0⟩) (⟨800000000, 0, 0⟩) qq988 (@Eq.refl Bool true)
   have qq990 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq517 8 Cash.Proof.eps))) 1 Cash.Proof.eps)
   have qq991 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨800000000, 0, 0⟩) (⟨0, 1600000000, 0⟩) qq990 (@Eq.refl Bool true)
   have qq992 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq517 8 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq993 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq987)) (Cash.Proof.mulL _ _ _ _ _ _ qq989 qq991 qq992)
   have qq994 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq981 qq993 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have qq995 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq491
   have qq996 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq489
   have qq997 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq491) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq998 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq491) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq999 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps))
   have qq1000 := Cash.L.sqLinked _ _ _ _ _ _ qq995 qq996 qq636 qq997 (Cash.Proof.left1 _ _ _ _ _ qq998 qq999)
   have qq1001 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps)
   have qq1002 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨320000, 0, 0⟩) (⟨320000, 0, 0⟩) qq1001 (@Eq.refl Bool true)
   have qq1003 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq491) 1 Cash.Proof.eps)
   have qq1004 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨320000, 0, 0⟩) (⟨0, 640000, 0⟩) qq1003 (@Eq.refl Bool true)
   have qq1005 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 640000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq491) 1 Cash.Proof.eps))
   have qq1006 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1000)) (Cash.Proof.mulL _ _ _ _ _ _ qq1002 qq1004 qq1005)
   have qq1007 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨12800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps))
   have qq1008 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨12800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨800000000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq520) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 12800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq907) 1 Cash.Proof.eps))
   have qq1009 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨12800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨800000000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq520) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 12800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq907) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨0, 1600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq517 8 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq1010 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq1007 qq1008) qq1009
   have qq1011 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨12800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨800000000, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 12800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq907) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq517 8 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 640000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq491) 1 Cash.Proof.eps))
   have qq1012 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq994 qq1006 (Cash.Proof.right0 _ _ _ _ _ qq1010 qq1011)
   have qq1013 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq514
   have qq1014 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq512
   have qq1015 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1016 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1017 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq512) 1 Cash.Proof.eps))
   have qq1018 := Cash.L.sqLinked _ _ _ _ _ _ qq1013 qq1014 qq293 qq1015 (Cash.Proof.left1 _ _ _ _ _ qq1016 qq1017)
   have qq1019 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq512) 1 Cash.Proof.eps)
   have qq1020 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨81920000, 0, 0⟩) (⟨81920000, 0, 0⟩) qq1019 (@Eq.refl Bool true)
   have qq1021 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps)
   have qq1022 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨81920000, 0, 0⟩) (⟨0, 163840000, 0⟩) qq1021 (@Eq.refl Bool true)
   have qq1023 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨81920000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq512) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 163840000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps))
   have qq1024 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1018)) (Cash.Proof.mulL _ _ _ _ _ _ qq1020 qq1022 qq1023)
   have qq1025 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨12800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨800000000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq520) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨81920000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq512) 1 Cash.Proof.eps))
   have qq1026 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨12800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨800000000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq520) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨81920000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq512) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨0, 12800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq907) 1 Cash.Proof.eps))
   have qq1027 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨12800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨800000000, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨81920000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq512) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨0, 12800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq907) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq517 8 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq1028 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq1025 qq1026) qq1027
   have qq1029 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 640000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq491) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 163840000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps))
   have qq1030 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨12800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨81920000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq512) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 12800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq907) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq517 8 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 640000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq491) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 163840000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq514) 1 Cash.Proof.eps)))
   have qq1031 := Cash.Proof.both _ _ _ _ _ _ _ qq1028 qq1029 qq1030
   have qq1032 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq1012 qq1024 qq1031
   have qq1033 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq912
   have qq1034 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1035 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1036 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq907) 1 Cash.Proof.eps))
   have qq1037 := Cash.L.sqLinked _ _ _ _ _ _ qq1033 qq909 qq955 qq1034 (Cash.Proof.left1 _ _ _ _ _ qq1035 qq1036)
   have qq1038 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12800000000, 0, 0⟩) (⟨12800000000, 0, 0⟩) qq978 rfl
   have qq1039 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps)
   have qq1040 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨12800000000, 0, 0⟩) (⟨0, 25600000000, 0⟩) qq1039 (@Eq.refl Bool true)
   have qq1041 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨12800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq907) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps))
   have qq1042 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1037)) (Cash.Proof.mulL _ _ _ _ _ _ qq1038 qq1040 qq1041)
   have qq1043 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 5000 Cash.Proof.eps))
   have qq1044 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 5000 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1045 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 5000 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1046 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq670)
   have qq1047 := Cash.L.sqLinked _ _ _ _ _ _ qq1043 qq668 qq648 qq1044 (Cash.Proof.left1 _ _ _ _ _ qq1045 qq1046)
   have qq1048 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40000, 0, 0⟩) (⟨40000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq670) rfl
   have qq1049 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 5000 Cash.Proof.eps))) 1 Cash.Proof.eps)
   have qq1050 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨40000, 0, 0⟩) (⟨0, 80000, 0⟩) qq1049 (@Eq.refl Bool true)
   have qq1051 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨40000, 0, 0⟩ qq670) (Cash.Proof.leaf ⟨0, 80000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 5000 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq1052 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1047)) (Cash.Proof.mulL _ _ _ _ _ _ qq1048 qq1050 qq1051)
   have qq1053 := Cash.Proof.hadd _ _ _ _ _ qq1042 qq1052 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have qq1054 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq907) 1 Cash.Proof.eps) (⟨0, 12800000000, 0⟩) (⟨12800000000, 0, 0⟩) rfl
   have qq1055 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨40000, 0, 0⟩ qq670)
   have qq1056 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨12800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨800000000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq520) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨81920000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq512) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨40000, 0, 0⟩ qq670)
   have qq1057 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1054 qq1055) qq1056
   have qq1058 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨12800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨800000000, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨81920000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq512) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨40000, 0, 0⟩ qq670)) (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq517 8 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq1059 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨0, 640000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq491) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 80000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq7 5000 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq1060 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 163840000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps))
   have qq1061 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 80000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 5000 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 640000, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq491) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 163840000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq912) 1 Cash.Proof.eps)))
   have qq1062 := Cash.Proof.both _ _ _ _ _ _ _ qq1059 qq1060 qq1061
   have qq1063 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨12800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨81920000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq512) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨40000, 0, 0⟩ qq670)) (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq517 8 Cash.Proof.eps))) 1 Cash.Proof.eps)))
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 80000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 5000 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 640000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq491) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 163840000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps))))
   have qq1064 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq1057 qq1058) qq1062 qq1063
   have qq1065 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq1032 qq1053 qq1064
   have qq1066 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ qq882) (Cash.Proof.leaf ⟨0, 4, 0⟩ qq367)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨12800000000, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨81920000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq512) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨40000, 0, 0⟩ qq670))
   have qq1067 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ qq882) (Cash.Proof.leaf ⟨0, 4, 0⟩ qq367)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
     ⟨12800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq489) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨81920000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq512) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨40000, 0, 0⟩ qq670))) (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq517 8 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq1068 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq473) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ qq882) (Cash.Proof.leaf
     ⟨0, 4, 0⟩ qq367)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨12800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨800000000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq520) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨81920000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq512) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨40000, 0, 0⟩ qq670))) (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq517 8 Cash.Proof.eps))) 1 Cash.Proof.eps)))
   have qq1069 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1066 qq1067) qq1068
   have qq1070 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Real.log qq141) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 163840000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps))
   have qq1071 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 163840000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Real.log qq141) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps))
   have qq1072 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 80000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 5000 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 640000, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq491) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 163840000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre
     (Real.log qq141) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps)))
   have qq1073 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1070 qq1071) qq1072
   have qq1074 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq473) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ qq882)
     (Cash.Proof.leaf ⟨0, 4, 0⟩ qq367)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨12800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨800000000, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨81920000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq512) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨40000, 0, 0⟩ qq670))) (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq517 8 Cash.Proof.eps))) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.leaf ⟨0, 80000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 5000 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 640000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq491) 1 Cash.Proof.eps)))
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 163840000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Real.log qq141) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨0, 25600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps))))
   have qq1075 := Cash.Proof.both _ _ _ _ _ _ _ qq1069 qq1073 qq1074
   have qq1076 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ qq904 qq1065 qq1075
   have qq1077 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq465
   have qq1078 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1079 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1080 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq447 78 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq1081 := Cash.L.sqLinked _ _ _ _ _ _ qq1077 qq812 qq715 qq1078 (Cash.Proof.left1 _ _ _ _ _ qq1079 qq1080)
   have qq1082 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512, 0, 0⟩) (⟨512, 0, 0⟩) qq819 rfl
   have qq1083 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps)
   have qq1084 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨512, 0, 0⟩) (⟨0, 1024, 0⟩) qq1083 (@Eq.refl Bool true)
   have qq1085 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq447 78 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1024, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq465) 1 Cash.Proof.eps))
   have qq1086 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1081)) (Cash.Proof.mulL _ _ _ _ _ _ qq1082 qq1084 qq1085)
   let qq1087 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq142 2 Cash.Proof.eps)
   have qq1088 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq1087
   let qq1089 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq142 4 Cash.Proof.eps)
   have qq1090 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq1089
   have qq1091 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq1087) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1092 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq1087) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1093 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1089) 1 Cash.Proof.eps))
   have qq1094 := Cash.L.sqLinked _ _ _ _ _ _ qq1088 qq1090 qq406 qq1091 (Cash.Proof.left1 _ _ _ _ _ qq1092 qq1093)
   have qq1095 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq1089) 1 Cash.Proof.eps)
   have qq1096 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq1095 (@Eq.refl Bool true)
   have qq1097 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq1087) 1 Cash.Proof.eps)
   have qq1098 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) qq1097 (@Eq.refl Bool true)
   have qq1099 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1089) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1087) 1 Cash.Proof.eps))
   have qq1100 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1094)) (Cash.Proof.mulL _ _ _ _ _ _ qq1096 qq1098 qq1099)
   have qq1101 := Cash.Proof.hadd _ _ _ _ _ qq1086 qq1100 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have qq1102 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq523
   have qq1103 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1104 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1105 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq517 8 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq1106 := Cash.L.sqLinked _ _ _ _ _ _ qq1102 qq983 qq553 qq1103 (Cash.Proof.left1 _ _ _ _ _ qq1104 qq1105)
   have qq1107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1600000000, 0, 0⟩) (⟨1600000000, 0, 0⟩) qq990 rfl
   have qq1108 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps)
   have qq1109 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1600000000, 0, 0⟩) (⟨0, 3200000000, 0⟩) qq1108 (@Eq.refl Bool true)
   have qq1110 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨1600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq517 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3200000000, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps))
   have qq1111 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1106)) (Cash.Proof.mulL _ _ _ _ _ _ qq1107 qq1109 qq1110)
   have qq1114 := fun (qq1112 : Cash.L.D qq585 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq574 qq575 qq577 (Cash.Proof.left0 _ _ _ _ _ qq578 qq580) _ _ 6 1 (Cash.L.refute _ _ qq563) (@Cash.L.topD ℝ _ _) (Cash.L.negD _ _ 5 qq573
     (Cash.L.packD _ _ qq570)) (@Cash.L.negD ℝ _ qq585 _ 2 qq583 qq1112) rfl
   have qq1115 := @Cash.L.unpackD ℝ qq10 qq585 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq1114)
   have qq1116 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨400000000, 0, 0⟩) (⟨0, 400000000, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq579) rfl
   have qq1117 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)
   have qq1118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨400000000, 0, 0⟩) (⟨400000000, 0, 0⟩) qq1117 (@Eq.refl Bool true)
   have qq1119 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨400000000, 0, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 400000000, 0⟩ qq579)
   have qq1120 := Cash.Proof.hmul _ _ _ _ _ qq1115 (@Cash.Proof.hpos ℝ qq10 (⟨400000000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1118 qq1116 qq1119)
   have qq1121 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq1111 qq1120 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have qq1124 := fun (qq1122 : Cash.L.D qq935 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq921 qq28 qq930 qq933 _ _ 5 _ (@Cash.L.topD ℝ qq10 qq920) (Cash.L.refute _ _ qq83) qq929 qq1122 rfl
   have qq1125 := @Cash.L.unpackD ℝ qq10 qq935 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq1124)
   have qq1126 := @Cash.Proof.hpos ℝ qq10 (⟨409600000000, 0, 0⟩) rfl
   have qq1127 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨409600000000, 0, 0⟩) (⟨0, 409600000000, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq78) rfl
   have qq1128 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps)
   have qq1129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨409600000000, 0, 0⟩) (⟨409600000000, 0, 0⟩) qq1128 (@Eq.refl Bool true)
   have qq1130 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨409600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 409600000000, 0⟩ qq78)
   have qq1131 := Cash.Proof.hmul _ _ _ _ _ qq1125 qq1126 (Cash.Proof.mulL _ _ _ _ _ _ qq1129 qq1127 qq1130)
   have qq1132 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq1121 qq1131 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have qq1133 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ qq1101 qq1132 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.ajs ℝ _ _ _)
     (@Cash.Proof.aj ℝ _ _ _))
   have qq1134 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq517 8 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1600000000, 0⟩) (⟨1600000000, 0, 0⟩) rfl
   have qq1135 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨400000000, 0, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps))
   have qq1136 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨400000000, 0, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨409600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps))
   have qq1137 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1134 qq1135) qq1136
   have qq1138 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq447 78 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq1089) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨400000000, 0, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨409600000000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq920) 1 Cash.Proof.eps)))
   have qq1139 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ qq882) (Cash.Proof.leaf ⟨0, 4, 0⟩ qq367)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
     ⟨12800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq489) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨81920000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq512) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨40000, 0, 0⟩ qq670))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨512, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq447 78 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1089) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf
     ⟨400000000, 0, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨409600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps))))
   have qq1140 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1137 qq1138) qq1139
   have qq1141 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq473) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ qq882) (Cash.Proof.leaf
     ⟨0, 4, 0⟩ qq367)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨12800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨800000000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq520) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨81920000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq512) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨40000, 0, 0⟩ qq670))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq447 78 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq1089) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨400000000, 0, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨409600000000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq920) 1 Cash.Proof.eps)))))
   have qq1142 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 163840000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Real.log qq141) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨0, 409600000000, 0⟩ qq78)
   have qq1143 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 409600000000, 0⟩ qq78) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 163840000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 4, 0⟩
     (Cash.Proof.pre (Real.log qq141) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps))
   have qq1144 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 80000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 5000 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 640000, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq491) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 409600000000, 0⟩ qq78) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 163840000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq514) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Real.log qq141) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps)))
   have qq1145 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq1142 qq1143) qq1144
   have qq1146 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq473) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ qq882)
     (Cash.Proof.leaf ⟨0, 4, 0⟩ qq367)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨12800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨800000000, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨81920000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq512) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨40000, 0, 0⟩ qq670))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq447 78 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1089) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨400000000, 0, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨409600000000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq920) 1 Cash.Proof.eps)))))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 80000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 5000 Cash.Proof.eps))) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨0, 640000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq491) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 409600000000, 0⟩ qq78) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 163840000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq514) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Real.log qq141) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps))))
   have qq1147 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1140 qq1141) qq1145 qq1146
   have qq1148 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq473) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
     ⟨2048, 0, 0⟩ qq882) (Cash.Proof.leaf ⟨0, 4, 0⟩ qq367)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨12800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨81920000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq512) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨40000, 0, 0⟩ qq670))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq447 78 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1089) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨400000000, 0, 0⟩ (Cash.Proof.pre
     (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨409600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps)))))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 80000, 0⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 5000 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 640000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq491) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 409600000000, 0⟩ qq78) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 163840000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Real.log qq141) 1 Cash.Proof.eps)))) (Cash.Proof.leaf
     ⟨0, 25600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 400000000, 0⟩ qq579) (Cash.Proof.leaf ⟨0, 3200000000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq523) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1087) 1 Cash.Proof.eps))))
   have qq1149 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq1076 qq1133 (Cash.Proof.right0 _ _ _ _ _ qq1147 qq1148)
   have qq1150 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq473) 1 Cash.Proof.eps) (⟨4096, 0, 0⟩) (⟨0, 4096, 0⟩) rfl
   have qq1151 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨1280000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq495) 1 Cash.Proof.eps))
   have qq1152 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨32686543929709909808843365, 0, 83332⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq425) (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq454) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq462) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1280000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq495) 1 Cash.Proof.eps))
   have qq1153 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1150 qq1151) qq1152
   have qq1154 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨32686543929709909808843365, 0, 83332⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq425) (Cash.Proof.leaf
     ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq454) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq462) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1280000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq495) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨6400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps))
   have qq1155 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps) (⟨0, 12800000000, 0⟩) (⟨12800000000, 0, 0⟩) rfl
   have qq1156 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps))
   have qq1157 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps))
   have qq1158 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1155 qq1156) qq1157
   have qq1159 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨81920000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq512) 1 Cash.Proof.eps))
   have qq1160 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq489) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨81920000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq512) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨40000, 0, 0⟩ qq670)
   have qq1161 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1158 qq1159) qq1160
   have qq1162 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ qq882) (Cash.Proof.leaf ⟨0, 4, 0⟩ qq367)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨800000000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq520) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨81920000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq512) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨40000, 0, 0⟩ qq670))
   have qq1163 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq447 78 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) rfl
   have qq1164 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1089) 1 Cash.Proof.eps))
   have qq1165 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1089) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨400000000, 0, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨409600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps)))
   have qq1166 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1163 qq1164) qq1165
   have qq1167 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ qq882) (Cash.Proof.leaf ⟨0, 4, 0⟩ qq367)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨800000000, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨81920000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq512) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨40000, 0, 0⟩ qq670))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1089) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨400000000, 0, 0⟩ (Cash.Proof.pre
     (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨409600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps))))
   have qq1168 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1161 qq1162) qq1166 qq1167
   have qq1169 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq1153 qq1154) qq1168 (@Cash.Proof.aj ℝ _ _ _)
   have qq1170 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨32686543929709909808843365, 0, 83332⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 1, 0⟩ qq425) (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq454) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq462) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1280000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq495) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨6400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ qq882) (Cash.Proof.leaf
     ⟨0, 4, 0⟩ qq367)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq489) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨81920000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq512) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨40000, 0, 0⟩ qq670))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq1089) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨400000000, 0, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨409600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps))))))
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 80000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 5000 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 640000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq491) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 409600000000, 0⟩ qq78) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 163840000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Real.log qq141) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps))))
   have qq1171 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4096, 0⟩ qq672) (Cash.Proof.leaf ⟨0, 47156714188958783500000000, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨0, 400000000, 0⟩ qq579)
   have qq1172 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq475) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps))
   have qq1173 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4096, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq475) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps)))
   have qq1174 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4096, 0⟩ qq672) (Cash.Proof.leaf ⟨0, 47156714188958783500000000, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 400000000, 0⟩ qq579)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq7 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq475) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3200000000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq523) 1 Cash.Proof.eps))))
   have qq1175 := Cash.Proof.both _ _ _ _ _ _ _ qq1171 (Cash.Proof.left1 _ _ _ _ _ qq1172 qq1173) qq1174
   have qq1176 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1024, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps))
   have qq1177 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq149) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1087) 1 Cash.Proof.eps))
   have qq1178 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps))) (Cash.Proof.node
     (Cash.Proof.leaf ⟨1, 0, 0⟩ qq149) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1087) 1 Cash.Proof.eps)))
   have qq1179 := Cash.Proof.both _ _ _ _ _ _ _ qq1176 qq1177 qq1178
   have qq1180 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4096, 0⟩ qq672) (Cash.Proof.leaf ⟨0, 47156714188958783500000000, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 400000000, 0⟩ qq579)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq7 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq475) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3200000000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq523) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq456) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq149) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1087) 1 Cash.Proof.eps))))
   have qq1181 := Cash.Proof.both _ _ _ _ _ _ _ qq1175 qq1179 qq1180
   have qq1182 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1169 qq1170) qq1181 (@Cash.Proof.aj ℝ _ _ _)
   have qq1184 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq487
   have qq1185 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq487) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1186 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq487) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1187 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 5000 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq1188 := Cash.L.sqLinked _ _ _ _ _ _ qq1184 qq1043 qq644 qq1185 (Cash.Proof.left1 _ _ _ _ _ qq1186 qq1187)
   have qq1189 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨80000, 0, 0⟩) (⟨80000, 0, 0⟩) qq1049 rfl
   have qq1190 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq487) 1 Cash.Proof.eps)
   have qq1191 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨80000, 0, 0⟩) (⟨0, 160000, 0⟩) qq1190 (@Eq.refl Bool true)
   have qq1192 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 5000 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 160000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq487) 1 Cash.Proof.eps))
   have qq1193 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1188)) (Cash.Proof.mulL _ _ _ _ _ _ qq1189 qq1191 qq1192)
   have qq1194 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq510
   have qq1195 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq512) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1196 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq512) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let qq1197 := Cash.Proof.pre (Cash.L.Lg qq510) 1 Cash.Proof.eps
   have qq1198 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1197)
   have qq1199 := Cash.L.sqLinked _ _ _ _ _ _ qq1014 qq1194 qq296 qq1195 (Cash.Proof.left0 _ _ _ _ _ qq1196 qq1198)
   have qq1200 := @Cash.Proof.cLeaf ℝ qq10 qq1197 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1201 := Cash.Proof.both _ _ _ _ _ _ _ qq1196 qq1200 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1202 := Cash.L.negD _ _ 4 qq1201 (Cash.L.packD _ _ qq1199)
   have qq1203 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq10 qq1197) rfl
   have qq1204 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq1019 rfl
   have qq1205 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq512) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1197)
   have qq1206 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq10 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1204 qq1203 qq1205) qq1202
   have qq1207 := @Cash.L.unpackD ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq512) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1197)) Cash.Proof.Kind.eq qq1206
   have qq1208 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 81920000, 0⟩) (⟨40960000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq1197) rfl
   have qq1209 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 81920000, 0⟩) (⟨0, 81920000, 0⟩) qq1019 rfl
   have qq1210 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 81920000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq512) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨40960000, 0, 0⟩ qq1197)
   have qq1211 := Cash.Proof.heqMul _ _ _ qq1207 (Cash.Proof.mulL _ _ _ _ _ _ qq1209 qq1208 qq1210)
   have qq1212 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq916
   have qq1213 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq914
   have qq1214 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1215 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1216 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq914) 1 Cash.Proof.eps))
   have qq1217 := Cash.L.sqLinked _ _ _ _ _ _ qq1212 qq1213 qq947 qq1214 (Cash.Proof.left1 _ _ _ _ _ qq1215 qq1216)
   have qq1218 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq914) 1 Cash.Proof.eps)
   have qq1219 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨51200000000, 0, 0⟩) (⟨51200000000, 0, 0⟩) qq1218 (@Eq.refl Bool true)
   have qq1220 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps)
   have qq1221 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨51200000000, 0, 0⟩) (⟨0, 102400000000, 0⟩) qq1220 (@Eq.refl Bool true)
   have qq1222 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq914) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps))
   have qq1223 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1217)) (Cash.Proof.mulL _ _ _ _ _ _ qq1219 qq1221 qq1222)
   have qq1224 := Cash.Proof.hadd _ _ _ _ _ qq1211 qq1223 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   let qq1226 := Cash.Proof.node (Cash.Proof.node qq373 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1089) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq147) 1 Cash.Proof.eps))
   have qq1227 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq10 qq142) (@Cash.Proof.normAtom ℝ _ _)
   have qq1228 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1089) 1 Cash.Proof.eps)) qq373
   have qq1229 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq1089) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1230 := Cash.Proof.both _ _ _ _ _ _ _ qq368 qq1229 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1231 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq147) 1 Cash.Proof.eps))
   have qq1232 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq1090 qq1227 qq153 qq409 qq1228 (Cash.Proof.left0 _ _ _ _ _ qq1230 qq1231)
   have qq1237 := fun (qq1235 : Cash.L.D qq1087 6) => Cash.L.Product.conflict _ _ _ qq404 _ _ _ (Cash.L.refute _ _ qq782) (Cash.L.refute _ _ qq782) qq1235 rfl
   have qq1239 := fun (qq1234 : Cash.L.D qq1089 6) => Cash.L.Product.conflict _ _ _ qq406 _ _ _ (Cash.L.refute _ _ qq1237) (Cash.L.refute _ _ qq1237) qq1234 rfl
   have qq1241 := fun (qq1233 : Cash.L.D qq147 6) => Cash.L.Product.conflict _ _ _ qq409 _ _ _ (Cash.L.refute _ _ qq1239) (Cash.L.refute _ _ qq782) qq1233 rfl
   have qq1242 := @Cash.L.weaken ℝ _ qq147 1 3 rfl (Cash.L.refute _ _ qq1241)
   have qq1243 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq1089) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1244 := Cash.Proof.both _ _ _ _ _ _ _ qq370 qq1243 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1245 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq147) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1246 := Cash.Proof.both _ _ _ _ _ _ _ qq1244 qq1245 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1248 := fun (qq1225 : Cash.L.D qq1226 3) => Cash.L.orClash _ _ _ _ qq1232 qq1242 (Cash.L.negD _ _ _ qq1246 qq1225)
   have qq1249 := @Cash.L.unpackD ℝ qq10 qq1226 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1248)
   have qq1250 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq1224 qq1249 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ qq373 _ _ _ _ (@Cash.Proof.ajs ℝ _ _ qq373) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.left0 ℝ _ _ _ _ _ _
     (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have qq1251 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 5000 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
     ⟨40960000, 0, 0⟩ qq1197) (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq914) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq147) 1 Cash.Proof.eps)))
   have qq1252 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 5000 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.leaf ⟨40960000, 0, 0⟩ qq1197) (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq914) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq147) 1 Cash.Proof.eps)))) (Cash.Proof.leaf
     ⟨0, 102400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps))
   have qq1253 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node qq373 (Cash.Proof.leaf ⟨0, 81920000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq512) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq1089) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 5000 Cash.Proof.eps))) 1 Cash.Proof.eps))
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨40960000, 0, 0⟩ qq1197) (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq914) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq147) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps)))
   have qq1254 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1251 qq1252) qq1253
   have qq1255 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node qq373 (Cash.Proof.leaf ⟨0, 81920000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq512) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq1089) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 5000 Cash.Proof.eps))) 1 Cash.Proof.eps))
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨40960000, 0, 0⟩ qq1197) (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq914) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq147) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 160000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq487) 1 Cash.Proof.eps))
   have qq1256 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq1193 qq1250 (Cash.Proof.left0 _ _ _ _ _ qq1254 qq1255)
   have qq1257 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq918
   have qq1258 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1259 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let qq1260 := Cash.Proof.pre (Cash.L.Lg qq918) 1 Cash.Proof.eps
   have qq1261 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1260)
   have qq1262 := Cash.L.sqLinked _ _ _ _ _ _ qq921 qq1257 qq939 qq1258 (Cash.Proof.left0 _ _ _ _ _ qq1259 qq1261)
   have qq1263 := @Cash.Proof.cLeaf ℝ qq10 qq1260 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1264 := Cash.Proof.both _ _ _ _ _ _ _ qq1259 qq1263 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1265 := Cash.L.negD _ _ 4 qq1264 (Cash.L.packD _ _ qq1262)
   have qq1266 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq10 qq1260) rfl
   have qq1267 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq1128 rfl
   have qq1268 := @Cash.Proof.aj ℝ qq10 qq932 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1260)
   have qq1269 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq10 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1267 qq1266 qq1268) qq1265
   have qq1270 := @Cash.L.unpackD ℝ qq10 (Cash.Proof.node qq932 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1260)) Cash.Proof.Kind.eq qq1269
   have qq1271 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 409600000000, 0⟩) (⟨204800000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq1260) rfl
   have qq1272 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 409600000000, 0⟩) (⟨0, 409600000000, 0⟩) qq1128 rfl
   have qq1273 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 409600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨204800000000, 0, 0⟩ qq1260)
   have qq1274 := Cash.Proof.heqMul _ _ _ qq1270 (Cash.Proof.mulL _ _ _ _ _ _ qq1272 qq1271 qq1273)
   let qq1276 := Cash.Proof.pre (Cash.L.Lg qq493) 1 Cash.Proof.eps
   let qq1277 := Cash.Proof.node (Cash.Proof.node qq584 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq491) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1276)
   have qq1278 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq493
   have qq1279 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1276) qq584
   have qq1280 := @Cash.Proof.cLeaf ℝ qq10 qq1276 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1281 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq491) 1 Cash.Proof.eps))
   have qq1282 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq491) 1 Cash.Proof.eps))
   have qq1283 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq578 qq1281) qq1280 qq1282
   have qq1284 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq1278 qq575 qq995 qq632 qq1279 qq1283
   have qq1285 := @Cash.L.weaken ℝ _ qq491 1 3 rfl (Cash.L.refute _ _ qq634)
   have qq1286 := @Cash.Proof.cLeaf ℝ qq10 qq1276 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1287 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq491) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1288 := Cash.Proof.both _ _ _ _ _ _ _ qq582 qq1287 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1289 := Cash.Proof.both _ _ _ _ _ _ _ qq1288 qq1286 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1291 := fun (qq1275 : Cash.L.D qq1277 3) => Cash.L.orClash _ _ _ _ qq1284 qq1285 (Cash.L.negD _ _ _ qq1289 qq1275)
   have qq1292 := @Cash.L.unpackD ℝ qq10 qq1277 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1291)
   have qq1293 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 640000, 0⟩) (⟨0, 640000, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq1276) rfl
   have qq1294 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 640000, 0⟩) (⟨0, 640000, 0⟩) qq1117 rfl
   have qq1295 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 640000, 0⟩) (⟨640000, 0, 0⟩) qq1003 rfl
   have qq1296 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 640000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨640000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq491) 1 Cash.Proof.eps))
   have qq1297 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 640000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨640000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq491) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨0, 640000, 0⟩ qq1276)
   have qq1298 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq1294 qq1295 qq1296) qq1293 qq1297
   have qq1299 := Cash.Proof.hadd _ _ _ _ _ qq1274 (Cash.Proof.heqMul _ _ _ qq1292 qq1298) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ _ _))
   have qq1300 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1089) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 640000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨0, 409600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps)))
   have qq1301 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node qq373 (Cash.Proof.leaf ⟨0, 81920000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq512) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq1089) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 640000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 409600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps))))
   have qq1302 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 5000 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.leaf ⟨40960000, 0, 0⟩ qq1197) (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq914) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq147) 1 Cash.Proof.eps)))) (Cash.Proof.node
     (Cash.Proof.leaf ⟨204800000000, 0, 0⟩ qq1260) (Cash.Proof.leaf ⟨640000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq491) 1 Cash.Proof.eps)))
   have qq1303 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 5000 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.node
     (Cash.Proof.node (Cash.Proof.leaf ⟨40960000, 0, 0⟩ qq1197) (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq914) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq147) 1 Cash.Proof.eps))))
     (Cash.Proof.node (Cash.Proof.leaf ⟨204800000000, 0, 0⟩ qq1260) (Cash.Proof.leaf ⟨640000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq491) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq916) 1 Cash.Proof.eps))
   have qq1304 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node qq373 (Cash.Proof.leaf ⟨0, 81920000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq512) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq1089) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 640000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 409600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps)))))
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 5000 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.leaf ⟨40960000, 0, 0⟩ qq1197) (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq914) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq147) 1 Cash.Proof.eps)))) (Cash.Proof.node
     (Cash.Proof.leaf ⟨204800000000, 0, 0⟩ qq1260) (Cash.Proof.leaf ⟨640000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq491) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps)))
   have qq1305 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1300 qq1301) (Cash.Proof.left0 _ _ _ _ _ qq1302 qq1303) qq1304
   have qq1306 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨0, 160000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq487) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 640000, 0⟩ qq1276)
   have qq1307 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node qq373 (Cash.Proof.leaf ⟨0, 81920000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq512) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq1089) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 640000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 409600000000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq920) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq7 5000 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨40960000, 0, 0⟩ qq1197) (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq914) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq147) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨204800000000, 0, 0⟩ qq1260) (Cash.Proof.leaf ⟨640000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq491) 1 Cash.Proof.eps))))
     (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 640000, 0⟩ qq1276) (Cash.Proof.leaf ⟨0, 160000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq487) 1 Cash.Proof.eps)))
   have qq1308 := Cash.Proof.both _ _ _ _ _ _ _ qq1305 qq1306 qq1307
   have qq1309 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq1256 qq1299 qq1308
   have qq1312 := fun (qq1310 : Cash.L.D qq81 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq28 qq44 qq46 qq80 _ _ _ _ (@Cash.L.topD ℝ qq10 qq27) qq49 qq74 qq1310 rfl
   have qq1313 := @Cash.L.unpackD ℝ qq10 qq81 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq1312)
   have qq1314 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨409600000000, 0, 0⟩) (⟨409600000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq78) rfl
   have qq1315 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨409600000000, 0, 0⟩) (⟨0, 2457600000000, 0⟩) qq98 rfl
   have qq1316 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have qq1317 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨409600000000, 0, 0⟩) (⟨0, 2457600000000, 0⟩) qq1316 rfl
   have qq1318 := Cash.Proof.mulL _ _ _ _ _ _ qq1315 qq1317 (@Cash.Proof.aj ℝ _ _ _)
   have qq1319 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨409600000000, 0, 0⟩ qq78) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2457600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨0, 2457600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have qq1320 := Cash.Proof.hmul _ _ _ _ _ qq1313 qq1126 (Cash.Proof.mulL _ _ _ _ _ _ qq1314 qq1318 qq1319)
   have qq1321 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1322 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1323 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps))
   have qq1324 := Cash.L.sqLinked _ _ _ _ _ _ qq575 qq1013 qq291 qq1321 (Cash.Proof.left0 _ _ _ _ _ qq1322 qq1323)
   have qq1325 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1326 := Cash.Proof.both _ _ _ _ _ _ _ qq1322 qq1325 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1327 := Cash.L.negD _ _ 4 qq1326 (Cash.L.packD _ _ qq1324)
   have qq1328 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq1117 rfl
   have qq1329 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq1021 rfl
   have qq1330 := @Cash.Proof.aj ℝ qq10 qq584 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps))
   have qq1331 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq10 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1328 qq1329 qq1330) qq1327
   have qq1332 := @Cash.L.unpackD ℝ qq10 (Cash.Proof.node qq584 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq qq1331
   have qq1333 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 327680000, 0⟩) (⟨0, 327680000, 0⟩) qq1117 rfl
   have qq1334 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 327680000, 0⟩) (⟨163840000, 0, 0⟩) qq1021 rfl
   have qq1335 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 327680000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨163840000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps))
   have qq1336 := Cash.Proof.heqMul _ _ _ qq1332 (Cash.Proof.mulL _ _ _ _ _ _ qq1333 qq1334 qq1335)
   have qq1339 := fun (qq1337 : Cash.L.D qq354 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq342 qq343 qq345 (Cash.Proof.left0 _ _ _ _ _ qq346 qq348) _ _ 6 1 (Cash.L.refute _ _ qq775) (@Cash.L.topD ℝ qq10 qq330) (Cash.L.negD _ _ 5 qq340
     (Cash.L.packD _ _ qq338)) (@Cash.L.negD ℝ _ qq354 _ 2 qq351 qq1337) rfl
   have qq1340 := @Cash.L.unpackD ℝ qq10 qq354 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq1339)
   have qq1341 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq347) rfl
   have qq1342 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) qq900 rfl
   have qq1343 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Real.log qq141) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 4, 0⟩ qq347)
   have qq1344 := Cash.Proof.hmul _ _ _ _ _ qq1340 (@Cash.Proof.hpos ℝ qq10 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1342 qq1341 qq1343)
   have qq1345 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq1336 qq1344 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have qq1346 := @Cash.Proof.aLeaf ℝ qq10 qq1260 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1347 := @Cash.Proof.cLeaf ℝ qq10 qq1260 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1348 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps))
   have qq1349 := Cash.L.sqLinked _ _ _ _ _ _ qq1257 qq1212 qq943 qq1346 (Cash.Proof.left0 _ _ _ _ _ qq1347 qq1348)
   have qq1350 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1351 := Cash.Proof.both _ _ _ _ _ _ _ qq1347 qq1350 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1352 := Cash.L.negD _ _ 4 qq1351 (Cash.L.packD _ _ qq1349)
   have qq1353 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq1260) rfl
   have qq1354 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq1220 rfl
   have qq1355 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1260) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps))
   have qq1356 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq10 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1353 qq1354 qq1355) qq1352
   have qq1357 := @Cash.L.unpackD ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1260) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq qq1356
   have qq1358 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 204800000000, 0⟩) (⟨0, 204800000000, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq1260) rfl
   have qq1359 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 204800000000, 0⟩) (⟨102400000000, 0, 0⟩) qq1220 rfl
   have qq1360 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 204800000000, 0⟩ qq1260) (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps))
   have qq1361 := Cash.Proof.heqMul _ _ _ qq1357 (Cash.Proof.mulL _ _ _ _ _ _ qq1358 qq1359 qq1360)
   have qq1362 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨163840000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Real.log qq141) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps))
   have qq1363 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 204800000000, 0⟩ qq1260) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨163840000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩
     (Cash.Proof.pre (Real.log qq141) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps)))
   have qq1364 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 327680000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 204800000000, 0⟩ qq1260) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
     ⟨163840000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Real.log qq141) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq916) 1 Cash.Proof.eps))))
   have qq1365 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1362 qq1363) qq1364
   have qq1366 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 327680000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 204800000000, 0⟩ qq1260) (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.leaf ⟨163840000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Real.log qq141) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq916) 1 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨0, 4, 0⟩ qq347)
   have qq1367 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq1345 qq1361 (Cash.Proof.left0 _ _ _ _ _ qq1365 qq1366)
   have qq1368 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨409600000000, 0, 0⟩ qq78) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨163840000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩
     (Cash.Proof.pre (Real.log qq141) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps)))
   have qq1369 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 204800000000, 0⟩ qq1260) (Cash.Proof.node (Cash.Proof.leaf ⟨409600000000, 0, 0⟩ qq78) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨163840000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq514) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Real.log qq141) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps))))
   have qq1370 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 327680000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 204800000000, 0⟩ qq1260) (Cash.Proof.node (Cash.Proof.leaf
     ⟨409600000000, 0, 0⟩ qq78) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨163840000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Real.log qq141) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps)))))
   have qq1371 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1368 qq1369) qq1370
   have qq1372 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2457600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2457600000000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 4, 0⟩ qq347)
   have qq1373 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 327680000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 204800000000, 0⟩ qq1260) (Cash.Proof.node (Cash.Proof.leaf
     ⟨409600000000, 0, 0⟩ qq78) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨163840000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Real.log qq141) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps)))))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2457600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2457600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 4, 0⟩ qq347))
   have qq1374 := Cash.Proof.both _ _ _ _ _ _ _ qq1371 qq1372 qq1373
   have qq1375 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq1320 qq1367 qq1374
   have qq1376 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq914) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1377 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq914) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1378 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps))
   have qq1379 := Cash.L.sqLinked _ _ _ _ _ _ qq1213 qq1033 qq951 qq1376 (Cash.Proof.left0 _ _ _ _ _ qq1377 qq1378)
   have qq1380 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1381 := Cash.Proof.both _ _ _ _ _ _ _ qq1377 qq1380 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1382 := Cash.L.negD _ _ 4 qq1381 (Cash.L.packD _ _ qq1379)
   have qq1383 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq1218 rfl
   have qq1384 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq1039 rfl
   have qq1385 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq914) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps))
   have qq1386 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq10 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1383 qq1384 qq1385) qq1382
   have qq1387 := @Cash.L.unpackD ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq914) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre
     (Cash.L.Lg qq912) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq qq1386
   have qq1388 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 51200000000, 0⟩) (⟨0, 51200000000, 0⟩) qq1218 rfl
   have qq1389 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 51200000000, 0⟩) (⟨25600000000, 0, 0⟩) qq1039 rfl
   have qq1390 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq914) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨25600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps))
   have qq1391 := Cash.Proof.heqMul _ _ _ qq1387 (Cash.Proof.mulL _ _ _ _ _ _ qq1388 qq1389 qq1390)
   have qq1392 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨0, 204800000000, 0⟩ qq1260) (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq914) 1 Cash.Proof.eps))
   have qq1393 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨409600000000, 0, 0⟩ qq78) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨163840000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨4, 0, 0⟩ (Cash.Proof.pre (Real.log qq141) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨25600000000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq912) 1 Cash.Proof.eps))
   have qq1394 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq914) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 204800000000, 0⟩ qq1260)) (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.leaf ⟨409600000000, 0, 0⟩ qq78) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨163840000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre
     (Real.log qq141) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨25600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps)))
   have qq1395 := Cash.Proof.both _ _ _ _ _ _ _ qq1392 qq1393 qq1394
   have qq1396 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 327680000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq914) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 204800000000, 0⟩ qq1260)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨409600000000, 0, 0⟩ qq78) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨163840000, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Real.log qq141) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps))))
     (Cash.Proof.leaf ⟨25600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps))))
   have qq1397 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 327680000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq914) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 204800000000, 0⟩ qq1260)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨409600000000, 0, 0⟩ qq78) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨163840000, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Real.log qq141) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps))))
     (Cash.Proof.leaf ⟨25600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2457600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2457600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 4, 0⟩ qq347))
   have qq1398 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1395 qq1396) qq1397
   have qq1399 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq1375 qq1391 qq1398
   have qq1400 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps) (⟨0, 640000, 0⟩) (⟨0, 327680000, 0⟩) (⟨0, 328320000, 0⟩) rfl
   have qq1401 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 328320000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 409600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps))
   have qq1402 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1089) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 328320000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨0, 409600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps)))
   have qq1403 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq1400 qq1401) qq1402
   have qq1404 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node qq373 (Cash.Proof.leaf ⟨0, 81920000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq512) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq1089) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 328320000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 409600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps))))
   have qq1405 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq914) 1 Cash.Proof.eps) (⟨51200000000, 0, 0⟩) (⟨0, 51200000000, 0⟩) rfl
   have qq1406 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨40960000, 0, 0⟩ qq1197)
   have qq1407 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨40960000, 0, 0⟩ qq1197) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq147) 1 Cash.Proof.eps))
   have qq1408 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1405 qq1406) qq1407
   have qq1409 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 5000 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf
     ⟨40960000, 0, 0⟩ qq1197) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq147) 1 Cash.Proof.eps)))
   have qq1410 := @Cash.Proof.cLeaf ℝ qq10 qq1260 (⟨204800000000, 0, 0⟩) (⟨0, 204800000000, 0⟩) rfl
   have qq1411 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨640000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq491) 1 Cash.Proof.eps))
   have qq1412 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 5000 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf
     ⟨40960000, 0, 0⟩ qq1197) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq147) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨640000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq491) 1 Cash.Proof.eps))
   have qq1413 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1408 qq1409) (Cash.Proof.left0 _ _ _ _ _ qq1410 qq1411) qq1412
   have qq1414 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps) (⟨0, 102400000000, 0⟩) (⟨102400000000, 0, 0⟩) rfl
   have qq1415 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨163840000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Real.log qq141) 1 Cash.Proof.eps)))
   have qq1416 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨409600000000, 0, 0⟩ qq78) (Cash.Proof.node (Cash.Proof.leaf ⟨163840000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre
     (Real.log qq141) 1 Cash.Proof.eps)))
   have qq1417 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1414 qq1415) qq1416
   have qq1418 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨409600000000, 0, 0⟩ qq78) (Cash.Proof.node (Cash.Proof.leaf ⟨163840000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩
     (Cash.Proof.pre (Real.log qq141) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨25600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps))
   have qq1419 := Cash.Proof.both _ _ _ _ _ _ _ qq1413 (Cash.Proof.right0 _ _ _ _ _ qq1417 qq1418) (@Cash.Proof.aj ℝ _ _ _)
   have qq1420 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1403 qq1404) qq1419 (@Cash.Proof.aj ℝ _ _ _)
   have qq1421 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨0, 640000, 0⟩ qq1276) (Cash.Proof.leaf ⟨0, 2457600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have qq1422 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 2457600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2457600000000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 640000, 0⟩ qq1276))
   have qq1423 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨0, 160000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq487) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 4, 0⟩ qq347)
   have qq1424 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2457600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 2457600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 640000, 0⟩ qq1276))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ qq347) (Cash.Proof.leaf
     ⟨0, 160000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq487) 1 Cash.Proof.eps)))
   have qq1425 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1421 qq1422) qq1423 qq1424
   have qq1426 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node qq373 (Cash.Proof.leaf ⟨0, 81920000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq512) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq1089) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 328320000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 409600000000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq920) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq7 5000 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨40960000, 0, 0⟩ qq1197) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq147) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨640000, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq491) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨409600000000, 0, 0⟩ qq78) (Cash.Proof.node (Cash.Proof.leaf ⟨163840000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq514) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Real.log qq141) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨25600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps))))) (Cash.Proof.node
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2457600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2457600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 640000, 0⟩ qq1276))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ qq347) (Cash.Proof.leaf ⟨0, 160000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq487) 1 Cash.Proof.eps))))
   have qq1427 := Cash.Proof.both _ _ _ _ _ _ _ qq1420 qq1425 qq1426
   have qq1428 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ qq1309 qq1399 qq1427
   have qq1429 := @Cash.Proof.aLeaf ℝ qq10 qq367 (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) rfl
   have qq1430 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨2048, 0, 0⟩ qq882) (Cash.Proof.leaf ⟨0, 3, 0⟩ qq367)
   have qq1431 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq512) 1 Cash.Proof.eps) (⟨81920000, 0, 0⟩) (⟨0, 81920000, 0⟩) rfl
   have qq1432 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps)))
   have qq1433 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨40000, 0, 0⟩ qq670)
   have qq1434 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1431 qq1432) qq1433
   have qq1435 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ qq882) (Cash.Proof.leaf ⟨0, 3, 0⟩ qq367)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨800000000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq520) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨40000, 0, 0⟩ qq670))
   have qq1436 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1429 qq1430) qq1434 qq1435
   have qq1437 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps) (⟨400000000, 0, 0⟩) (⟨0, 328320000, 0⟩) (⟨71680000, 0, 0⟩) rfl
   have qq1438 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps) (⟨409600000000, 0, 0⟩) (⟨0, 409600000000, 0⟩) rfl
   have qq1439 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨71680000, 0, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps))
   have qq1440 := Cash.Proof.both _ _ _ _ _ _ _ qq1437 qq1438 qq1439
   have qq1441 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨71680000, 0, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps))
   have qq1442 := Cash.Proof.both _ _ _ _ _ _ _ qq1229 qq1440 qq1441
   have qq1443 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ qq882) (Cash.Proof.leaf ⟨0, 3, 0⟩ qq367)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨800000000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq520) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨40000, 0, 0⟩ qq670))) (Cash.Proof.leaf ⟨71680000, 0, 0⟩ (Cash.Proof.pre
     (Real.log qq7) 1 Cash.Proof.eps))
   have qq1444 := Cash.Proof.both _ _ _ _ _ _ _ qq1436 qq1442 qq1443
   have qq1445 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨32686543929709909808843365, 0, 83332⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq425)
     (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq454) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq462) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1280000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq495) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨6400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ qq882) (Cash.Proof.leaf
     ⟨0, 3, 0⟩ qq367)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨40000, 0, 0⟩ qq670))) (Cash.Proof.leaf ⟨71680000, 0, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)))
   have qq1446 := @Cash.Proof.cLeaf ℝ qq10 qq78 (⟨0, 409600000000, 0⟩) (⟨409600000000, 0, 0⟩) rfl
   have qq1447 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq514) 1 Cash.Proof.eps) (⟨0, 163840000, 0⟩) (⟨163840000, 0, 0⟩) rfl
   have qq1448 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Real.log qq141) 1 Cash.Proof.eps) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have qq1449 := Cash.Proof.both _ _ _ _ _ _ _ qq1447 qq1448 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1450 := Cash.Proof.both _ _ _ _ _ _ _ qq1446 qq1449 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1451 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps) (⟨0, 25600000000, 0⟩) (⟨25600000000, 0, 0⟩) rfl
   have qq1452 := Cash.Proof.both _ _ _ _ _ _ _ qq1450 qq1451 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1453 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 5000 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 80000, 0⟩) (⟨80000, 0, 0⟩) rfl
   have qq1454 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨40960000, 0, 0⟩ qq1197) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq147) 1 Cash.Proof.eps)))
   have qq1455 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq491) 1 Cash.Proof.eps) (⟨0, 640000, 0⟩) (⟨640000, 0, 0⟩) rfl
   have qq1456 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨40960000, 0, 0⟩ qq1197) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq147) 1 Cash.Proof.eps)))
   have qq1457 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1453 qq1454) qq1455 qq1456
   have qq1458 := Cash.Proof.both _ _ _ _ _ _ _ qq1457 qq1452 qq1456
   have qq1459 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1444 qq1445) qq1458 (@Cash.Proof.aj ℝ _ _ _)
   have qq1460 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 47156714188958783500000000, 83332⟩) (⟨0, 2457600000000, 0⟩)
     (⟨0, 47156714393757964300000000, 83332⟩) rfl
   have qq1461 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 4096, 0⟩ qq672) (Cash.Proof.leaf ⟨0, 47156714393757964300000000, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have qq1462 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4096, 0⟩ qq672) (Cash.Proof.leaf ⟨0, 47156714393757964300000000, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨0, 400000000, 0⟩ qq579)
   have qq1463 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1460 qq1461) qq1462
   have qq1464 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2457600000000, 0⟩
     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have qq1465 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq475) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 640000, 0⟩ qq1276)
   have qq1466 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 640000, 0⟩ qq1276) (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq475) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 3200000000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq523) 1 Cash.Proof.eps))
   have qq1467 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨0, 2457600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 640000, 0⟩ qq1276) (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq475) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 3200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps)))
   have qq1468 := Cash.Proof.both _ _ _ _ _ _ _ qq1464 (Cash.Proof.left0 _ _ _ _ _ qq1465 qq1466) qq1467
   have qq1469 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4096, 0⟩ qq672) (Cash.Proof.leaf ⟨0, 47156714393757964300000000, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 400000000, 0⟩ qq579)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq7 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2457600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.leaf ⟨0, 640000, 0⟩ qq1276) (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq475) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 3200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps))))
   have qq1470 := Cash.Proof.both _ _ _ _ _ _ _ qq1463 qq1468 qq1469
   have qq1471 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq149) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1087) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 160000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq487) 1 Cash.Proof.eps))
   have qq1472 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps))) (Cash.Proof.node
     (Cash.Proof.leaf ⟨0, 160000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq487) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq149) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1087) 1 Cash.Proof.eps))))
   have qq1473 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 4, 0⟩ qq347) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq456) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 160000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq487) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq149) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq1087) 1 Cash.Proof.eps)))))
   have qq1474 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1471 qq1472) qq1473
   have qq1475 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4096, 0⟩ qq672) (Cash.Proof.leaf ⟨0, 47156714393757964300000000, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 400000000, 0⟩ qq579)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq7 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2457600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.leaf ⟨0, 640000, 0⟩ qq1276) (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq475) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 3200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps))))) (Cash.Proof.node
     (Cash.Proof.leaf ⟨0, 4, 0⟩ qq347) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps)))
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 160000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq487) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq149) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq1087) 1 Cash.Proof.eps))))))
   have qq1476 := Cash.Proof.both _ _ _ _ _ _ _ qq1470 qq1474 qq1475
   have qq1477 := Cash.Proof.both _ _ _ _ _ _ _ qq1459 qq1476 (@Cash.Proof.aj ℝ _ _ _)
   let qq1480 := Cash.Proof.pre (Cash.L.Lg qq469) 1 Cash.Proof.eps
   let qq1481 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq882) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1480) qq673)
   have qq1482 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq469
   have qq1483 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq882) qq673
   have qq1484 := @Cash.Proof.cLeaf ℝ qq10 qq882 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1485 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1480)
   have qq1486 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1480)
   have qq1487 := Cash.Proof.both _ _ _ _ _ _ _ qq1484 (Cash.Proof.left1 _ _ _ _ _ qq676 qq1485) qq1486
   have qq1488 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq879 qq482 qq1482 qq703 qq1483 qq1487
   have qq1489 := @Cash.L.weaken ℝ _ qq469 1 3 rfl (Cash.L.refute _ _ qq705)
   have qq1490 := @Cash.Proof.cLeaf ℝ qq10 qq1480 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1491 := @Cash.Proof.cLeaf ℝ qq10 qq672 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1492 := Cash.Proof.both _ _ _ _ _ _ _ qq1490 qq1491 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1493 := Cash.Proof.both _ _ _ _ _ _ _ qq885 qq1492 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1495 := fun (qq1479 : Cash.L.D qq1481 3) => Cash.L.orClash _ _ _ _ qq1488 qq1489 (Cash.L.negD _ _ _ qq1493 qq1479)
   have qq1496 := @Cash.L.unpackD ℝ qq10 qq1481 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1495)
   have qq1497 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2048, 0⟩) (⟨0, 2048, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq882) rfl
   have qq1498 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2048, 0⟩) (⟨2048, 0, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq1480) rfl
   have qq1499 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2048, 0⟩) (⟨0, 2048, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq672) rfl
   have qq1500 := Cash.Proof.mulL _ _ _ _ _ _ qq1498 qq1499 (@Cash.Proof.aj ℝ _ _ _)
   have qq1501 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq882) (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ qq1480) (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq672))
   have qq1502 := Cash.Proof.heqMul _ _ _ qq1496 (Cash.Proof.mulL _ _ _ _ _ _ qq1497 qq1500 qq1501)
   let qq1504 := Cash.Proof.pre (Cash.L.Lg qq500) 1 Cash.Proof.eps
   let qq1505 := Cash.Proof.node qq584 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1504) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps)))
   have qq1506 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq502
   have qq1507 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq500
   have qq1508 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps)) qq584
   have qq1509 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1510 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1504)
   have qq1511 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1504)
   have qq1512 := Cash.Proof.both _ _ _ _ _ _ _ qq578 (Cash.Proof.left1 _ _ _ _ _ qq1509 qq1510) qq1511
   have qq1513 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq1506 qq575 qq1507 qq612 qq1508 qq1512
   have qq1514 := @Cash.L.weaken ℝ _ qq500 1 3 rfl (Cash.L.refute _ _ qq614)
   have qq1515 := @Cash.Proof.cLeaf ℝ qq10 qq1504 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1516 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1517 := Cash.Proof.both _ _ _ _ _ _ _ qq1515 qq1516 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1518 := Cash.Proof.both _ _ _ _ _ _ _ qq582 qq1517 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1520 := fun (qq1503 : Cash.L.D qq1505 3) => Cash.L.orClash _ _ _ _ qq1513 qq1514 (Cash.L.negD _ _ _ qq1518 qq1503)
   have qq1521 := @Cash.L.unpackD ℝ qq10 qq1505 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1520)
   have qq1522 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10240000, 0⟩) (⟨0, 10240000, 0⟩) qq1117 rfl
   have qq1523 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 10240000, 0⟩) (⟨10240000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq1504) rfl
   have qq1524 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps)
   have qq1525 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10240000, 0⟩) (⟨0, 10240000, 0⟩) qq1524 (@Eq.refl Bool true)
   have qq1526 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨10240000, 0, 0⟩ qq1504) (Cash.Proof.leaf ⟨0, 10240000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps))
   have qq1527 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 10240000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ qq1504) (Cash.Proof.leaf ⟨0, 10240000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq502) 1 Cash.Proof.eps)))
   have qq1528 := Cash.Proof.mulL _ _ _ _ _ _ qq1522 (Cash.Proof.mulL _ _ _ _ _ _ qq1523 qq1525 qq1526) qq1527
   have qq1531 := fun (qq1529 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq670) qq678) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq482 qq668 qq669 qq674 _ _ 5 2 (@Cash.L.topD ℝ qq10 qq481) (Cash.L.refute _ _ qq650) qq667
     (@Cash.L.negD ℝ _ _ _ 1 qq677 qq1529) rfl
   have qq1532 := Cash.L.negD _ _ _ qq677 (Cash.L.refute _ _ qq1531)
   have qq1533 := @Cash.L.unpackD ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq670) qq673) Cash.Proof.Kind.ge qq1532
   have qq1534 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨40000, 0, 0⟩) (⟨0, 40000, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq670) rfl
   have qq1535 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40000, 0, 0⟩) (⟨40000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq672) rfl
   have qq1536 := Cash.Proof.mulL _ _ _ _ _ _ qq1534 qq1535 (@Cash.Proof.aj ℝ _ _ _)
   have qq1537 := Cash.Proof.hmul _ _ _ _ _ qq1533 (@Cash.Proof.hpos ℝ qq10 (⟨40000, 0, 0⟩) rfl) qq1536
   have qq1538 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ qq1521 qq1528) qq1537 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have qq1539 := @Cash.Proof.hpos ℝ qq10 (⟨50000000, 0, 34657358⟩) rfl
   have qq1540 := @Cash.Proof.cLeaf ℝ qq10 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have qq1541 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have qq1542 := Cash.L.log2Lower _ _ qq29 (Cash.Proof.left0 _ _ _ _ _ qq1540 qq1541)
   have qq1543 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1544 := Cash.Proof.both _ _ _ _ _ _ _ qq1540 qq1543 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1545 := Cash.L.negD _ _ 1 qq1544 (Cash.L.packD _ _ qq1542)
   have qq1546 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps) rfl
   have qq1547 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) qq98 rfl
   have qq1548 := Cash.Proof.mulL _ _ _ _ _ _ qq1546 qq1547 (@Cash.Proof.aj ℝ _ _ _)
   have qq1549 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
   have qq1550 := Cash.Proof.both _ _ _ _ _ _ _ qq68 qq1549 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1551 := Cash.L.negD _ _ _ qq1550 (Cash.L.posScaleD _ _ _ 2 qq1539 qq1548 qq1545)
   have qq1552 := @Cash.L.unpackD ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq1551
   have qq1553 := @Cash.Proof.hpos ℝ qq10 (⟨32686543929709909808926698, 0, 83332⟩) rfl
   have qq1554 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32686543929709909808926698, 0, 83332⟩) (⟨0, 32686543929709909808926698, 83332⟩) (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps) rfl
   have qq1555 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨32686543929709909808926698, 0, 83332⟩) (⟨47156714869286361100000000, 0, 83332⟩) qq98 rfl
   have qq1556 := Cash.Proof.mulL _ _ _ _ _ _ qq1554 qq1555 (@Cash.Proof.aj ℝ _ _ _)
   have qq1557 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq1538 (Cash.Proof.hmul _ _ _ _ _ qq1552 qq1553 qq1556) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.left0 ℝ _ _ _ _ _ _
     (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have qq1558 := @Cash.Proof.aLeaf ℝ qq10 qq672 (⟨0, 2048, 0⟩) (⟨40000, 0, 0⟩) (⟨37952, 0, 0⟩) rfl
   have qq1559 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨10240000, 0, 0⟩ qq1504) (Cash.Proof.leaf ⟨37952, 0, 0⟩ qq672)
   have qq1560 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ qq1504) (Cash.Proof.leaf ⟨37952, 0, 0⟩ qq672)) (Cash.Proof.leaf ⟨47156714869286361100000000, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have qq1561 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1558 qq1559) qq1560
   have qq1562 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨2048, 0, 0⟩ qq1480) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ qq1504) (Cash.Proof.leaf ⟨37952, 0, 0⟩ qq672)) (Cash.Proof.leaf
     ⟨47156714869286361100000000, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have qq1563 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ qq1480) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ qq1504) (Cash.Proof.leaf ⟨37952, 0, 0⟩ qq672)) (Cash.Proof.leaf
     ⟨47156714869286361100000000, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 10240000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps))
   have qq1564 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1561 qq1562) qq1563
   have qq1565 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq882) (Cash.Proof.leaf ⟨0, 40000, 0⟩ qq670)
   have qq1566 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq882) (Cash.Proof.leaf ⟨0, 40000, 0⟩ qq670)) (Cash.Proof.leaf ⟨0, 10240000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps))
   have qq1567 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 32686543929709909808926698, 83332⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq882) (Cash.Proof.leaf ⟨0, 40000, 0⟩ qq670)) (Cash.Proof.leaf
     ⟨0, 10240000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)))
   have qq1568 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1565 qq1566) qq1567
   have qq1569 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 32686543929709909808926698, 83332⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq882) (Cash.Proof.leaf ⟨0, 40000, 0⟩ qq670))
     (Cash.Proof.leaf ⟨0, 10240000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ qq1480) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ qq1504)
     (Cash.Proof.leaf ⟨37952, 0, 0⟩ qq672)) (Cash.Proof.leaf ⟨47156714869286361100000000, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 10240000, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps)))
   have qq1570 := Cash.Proof.both _ _ _ _ _ _ _ qq1568 qq1564 qq1569
   have qq1571 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq1502 qq1557 qq1570
   have qq1572 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1573 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1574 := Cash.L.sqLinked _ _ _ _ _ _ qq982 qq574 qq561 qq1572 (Cash.Proof.left0 _ _ _ _ _ qq1573 qq580)
   have qq1575 := @Cash.Proof.cLeaf ℝ qq10 qq579 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1576 := Cash.Proof.both _ _ _ _ _ _ _ qq1573 qq1575 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1577 := Cash.L.negD _ _ 4 qq1576 (Cash.L.packD _ _ qq1574)
   have qq1578 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq10 qq579) rfl
   have qq1579 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq988 rfl
   have qq1580 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq579)
   have qq1581 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq10 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1579 qq1578 qq1580) qq1577
   have qq1582 := @Cash.L.unpackD ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq579)) Cash.Proof.Kind.eq qq1581
   have qq1583 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 800000000, 0⟩) (⟨400000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq579) rfl
   have qq1584 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 800000000, 0⟩) (⟨0, 800000000, 0⟩) qq988 rfl
   have qq1585 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨400000000, 0, 0⟩ qq579)
   have qq1586 := Cash.Proof.heqMul _ _ _ qq1582 (Cash.Proof.mulL _ _ _ _ _ _ qq1584 qq1583 qq1585)
   have qq1587 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq452
   have qq1588 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq450
   have qq1589 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq452) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1590 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq452) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1591 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq450) 1 Cash.Proof.eps))
   have qq1592 := Cash.L.sqLinked _ _ _ _ _ _ qq1587 qq1588 qq743 qq1589 (Cash.Proof.left1 _ _ _ _ _ qq1590 qq1591)
   have qq1593 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq450) 1 Cash.Proof.eps)
   have qq1594 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) qq1593 (@Eq.refl Bool true)
   have qq1595 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq452) 1 Cash.Proof.eps)
   have qq1596 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) qq1595 (@Eq.refl Bool true)
   have qq1597 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq450) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 16, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq452) 1 Cash.Proof.eps))
   have qq1598 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1592)) (Cash.Proof.mulL _ _ _ _ _ _ qq1594 qq1596 qq1597)
   have qq1599 := Cash.Proof.hadd _ _ _ _ _ qq1586 qq1598 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have qq1600 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨0, 40000, 0⟩ qq670) (Cash.Proof.leaf ⟨0, 800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps))
   have qq1601 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq882) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 40000, 0⟩ qq670))
   have qq1602 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq882) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 40000, 0⟩ qq670)))
     (Cash.Proof.leaf ⟨0, 10240000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps))
   have qq1603 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1600 qq1601) qq1602
   have qq1604 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 32686543929709909808926698, 83332⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq882) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 800000000, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 40000, 0⟩ qq670))) (Cash.Proof.leaf ⟨0, 10240000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)))
   have qq1605 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ qq1480) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ qq1504) (Cash.Proof.leaf ⟨37952, 0, 0⟩ qq672)) (Cash.Proof.leaf
     ⟨47156714869286361100000000, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨400000000, 0, 0⟩ qq579) (Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq450) 1 Cash.Proof.eps)))
   have qq1606 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 10240000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 16, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq452) 1 Cash.Proof.eps))
   have qq1607 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ qq1480) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ qq1504) (Cash.Proof.leaf ⟨37952, 0, 0⟩ qq672))
     (Cash.Proof.leaf ⟨47156714869286361100000000, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨400000000, 0, 0⟩ qq579) (Cash.Proof.leaf ⟨8, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq450) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10240000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 16, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq452) 1 Cash.Proof.eps)))
   have qq1608 := Cash.Proof.both _ _ _ _ _ _ _ qq1605 qq1606 qq1607
   have qq1609 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 32686543929709909808926698, 83332⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq882) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 40000, 0⟩ qq670))) (Cash.Proof.leaf ⟨0, 10240000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ qq1480) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ qq1504) (Cash.Proof.leaf ⟨37952, 0, 0⟩ qq672)) (Cash.Proof.leaf ⟨47156714869286361100000000, 0, 83332⟩
     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨400000000, 0, 0⟩ qq579) (Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq450) 1 Cash.Proof.eps))))
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10240000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 16, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq452) 1 Cash.Proof.eps))))
   have qq1610 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1603 qq1604) qq1608 qq1609
   have qq1611 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq1571 qq1599 qq1610
   have qq1612 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq498
   have qq1613 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq498) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1614 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq498) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1615 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 156 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq1616 := Cash.L.sqLinked _ _ _ _ _ _ qq1612 qq825 qq620 qq1613 (Cash.Proof.left1 _ _ _ _ _ qq1614 qq1615)
   have qq1617 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2560000, 0, 0⟩) (⟨2560000, 0, 0⟩) qq832 rfl
   have qq1618 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq498) 1 Cash.Proof.eps)
   have qq1619 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2560000, 0, 0⟩) (⟨0, 5120000, 0⟩) qq1618 (@Eq.refl Bool true)
   have qq1620 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 5120000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq498) 1 Cash.Proof.eps))
   have qq1621 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1616)) (Cash.Proof.mulL _ _ _ _ _ _ qq1617 qq1619 qq1620)
   have qq1622 := @Cash.Proof.epsL ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have qq1623 := Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193493, 0, 0⟩) qq1622 rfl
   have qq1624 := @Cash.Proof.epsL ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have qq1625 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) qq1624 rfl
   have qq1626 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 193493, 0⟩) (⟨193493, 0, 0⟩) rfl
   have qq1627 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨83333, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have qq1628 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ qq29 qq38 (@Cash.Proof.hpos ℝ qq10 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq10 (⟨5, 0, 0⟩) rfl) qq1623 qq1625 (Cash.Proof.left0 _ _ _ _ _ qq1626 qq1627) (@Eq.refl Bool true)
   have qq1629 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨83333, 0, 0⟩) (⟨0, 83333, 0⟩) rfl
   have qq1630 := Cash.Proof.both _ _ _ _ _ _ _ qq1626 qq1629 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1631 := Cash.L.negD _ _ 1 qq1630 (Cash.L.packD _ _ qq1628)
   have qq1632 := Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 193492⟩) (⟨1, 0, 0⟩) qq98 rfl
   have qq1633 := Cash.Proof.mLeaf _ _ _ (⟨0, 83333, 0⟩) (⟨1, 0, 193492⟩) (⟨0, 83333, 193492⟩) qq1316 rfl
   have qq1634 := Cash.Proof.mulL _ _ _ _ _ _ qq1632 qq1633 (@Cash.Proof.aj ℝ _ _ _)
   have qq1635 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ qq10 (⟨1, 0, 193492⟩) rfl) qq1634 qq1631
   have qq1636 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 83333, 193492⟩) (⟨83333, 0, 193492⟩) rfl
   have qq1637 := Cash.Proof.both _ _ _ _ _ _ _ qq1543 qq1636 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1638 := @Cash.L.unpackD ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨83333, 0, 193492⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ qq1637 qq1635)
   have qq1639 := @Cash.Proof.hpos ℝ qq10 (⟨475528396800000000, 0, 83332⟩) rfl
   have qq1640 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨475528396800000000, 0, 83332⟩) (⟨0, 475528396800000000, 83332⟩) qq98 rfl
   have qq1641 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 193492⟩) (⟨475528396800000000, 0, 83332⟩) (⟨2457600000000, 0, 0⟩) qq1316 rfl
   have qq1642 := Cash.Proof.mulL _ _ _ _ _ _ qq1640 qq1641 (@Cash.Proof.aj ℝ _ _ _)
   have qq1643 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq1621 (Cash.Proof.hmul _ _ _ _ _ qq1638 qq1639 qq1642) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ _ _))
   have qq1644 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq495) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1645 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq495) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1646 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1276)
   have qq1647 := Cash.L.sqLinked _ _ _ _ _ _ qq824 qq1278 qq628 qq1644 (Cash.Proof.left0 _ _ _ _ _ qq1645 qq1646)
   have qq1648 := Cash.Proof.both _ _ _ _ _ _ _ qq1645 qq1286 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1649 := Cash.L.negD _ _ 4 qq1648 (Cash.L.packD _ _ qq1647)
   have qq1650 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq10 qq1276) rfl
   have qq1651 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq830 rfl
   have qq1652 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq495) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1276)
   have qq1653 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq10 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1651 qq1650 qq1652) qq1649
   have qq1654 := @Cash.L.unpackD ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq495) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1276)) Cash.Proof.Kind.eq qq1653
   have qq1655 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1280000, 0⟩) (⟨640000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq1276) rfl
   have qq1656 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1280000, 0⟩) (⟨0, 1280000, 0⟩) qq830 rfl
   have qq1657 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1280000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq495) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨640000, 0, 0⟩ qq1276)
   have qq1658 := Cash.Proof.heqMul _ _ _ qq1654 (Cash.Proof.mulL _ _ _ _ _ _ qq1656 qq1655 qq1657)
   have qq1659 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq477
   have qq1660 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq477) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1661 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq477) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1662 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq475) 1 Cash.Proof.eps))
   have qq1663 := Cash.L.sqLinked _ _ _ _ _ _ qq1659 qq839 qq691 qq1660 (Cash.Proof.left1 _ _ _ _ _ qq1661 qq1662)
   have qq1664 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4096, 0, 0⟩) (⟨4096, 0, 0⟩) qq852 rfl
   have qq1665 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq477) 1 Cash.Proof.eps)
   have qq1666 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4096, 0, 0⟩) (⟨0, 8192, 0⟩) qq1665 (@Eq.refl Bool true)
   have qq1667 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq475) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 8192, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq477) 1 Cash.Proof.eps))
   have qq1668 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1663)) (Cash.Proof.mulL _ _ _ _ _ _ qq1664 qq1666 qq1667)
   have qq1669 := Cash.Proof.hadd _ _ _ _ _ qq1658 qq1668 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have qq1670 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1671 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1672 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps))
   have qq1673 := Cash.L.sqLinked _ _ _ _ _ _ qq867 qq1102 qq549 qq1670 (Cash.Proof.left0 _ _ _ _ _ qq1671 qq1672)
   have qq1674 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1675 := Cash.Proof.both _ _ _ _ _ _ _ qq1671 qq1674 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1676 := Cash.L.negD _ _ 4 qq1675 (Cash.L.packD _ _ qq1673)
   have qq1677 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq872 rfl
   have qq1678 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq1108 rfl
   have qq1679 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps))
   have qq1680 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq10 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1677 qq1678 qq1679) qq1676
   have qq1681 := @Cash.L.unpackD ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre
     (Cash.L.Lg qq523) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq qq1680
   have qq1682 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 6400000000, 0⟩) (⟨0, 6400000000, 0⟩) qq872 rfl
   have qq1683 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 6400000000, 0⟩) (⟨3200000000, 0, 0⟩) qq1108 rfl
   have qq1684 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 6400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps))
   have qq1685 := Cash.Proof.heqMul _ _ _ qq1681 (Cash.Proof.mulL _ _ _ _ _ _ qq1682 qq1683 qq1684)
   have qq1686 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq1669 qq1685 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ _ _))
   have qq1687 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq460
   have qq1688 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq458
   have qq1689 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1690 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1691 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq458) 1 Cash.Proof.eps))
   have qq1692 := Cash.L.sqLinked _ _ _ _ _ _ qq1687 qq1688 qq727 qq1689 (Cash.Proof.left1 _ _ _ _ _ qq1690 qq1691)
   have qq1693 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq458) 1 Cash.Proof.eps)
   have qq1694 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) qq1693 (@Eq.refl Bool true)
   have qq1695 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps)
   have qq1696 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨64, 0, 0⟩) (⟨0, 128, 0⟩) qq1695 (@Eq.refl Bool true)
   have qq1697 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq458) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps))
   have qq1698 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1692)) (Cash.Proof.mulL _ _ _ _ _ _ qq1694 qq1696 qq1697)
   have qq1699 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq508
   have qq1700 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq506
   have qq1701 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq508) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1702 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq508) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1703 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq506) 1 Cash.Proof.eps))
   have qq1704 := Cash.L.sqLinked _ _ _ _ _ _ qq1699 qq1700 qq600 qq1701 (Cash.Proof.left1 _ _ _ _ _ qq1702 qq1703)
   have qq1705 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq506) 1 Cash.Proof.eps)
   have qq1706 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20480000, 0, 0⟩) (⟨20480000, 0, 0⟩) qq1705 (@Eq.refl Bool true)
   have qq1707 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq508) 1 Cash.Proof.eps)
   have qq1708 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨20480000, 0, 0⟩) (⟨0, 40960000, 0⟩) qq1707 (@Eq.refl Bool true)
   have qq1709 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq506) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 40960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq508) 1 Cash.Proof.eps))
   have qq1710 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1704)) (Cash.Proof.mulL _ _ _ _ _ _ qq1706 qq1708 qq1709)
   have qq1711 := Cash.Proof.hadd _ _ _ _ _ qq1698 qq1710 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have qq1712 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨640000, 0, 0⟩ qq1276) (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq475) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨3200000000, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq458) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq506) 1 Cash.Proof.eps)))
   have qq1713 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 8192, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq477) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 40960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq508) 1 Cash.Proof.eps))
   have qq1714 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8192, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq477) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨0, 40960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq508) 1 Cash.Proof.eps)))
   have qq1715 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨640000, 0, 0⟩ qq1276) (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq475) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨3200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq458) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq506) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8192, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq477) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 40960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq508) 1 Cash.Proof.eps))))
   have qq1716 := Cash.Proof.both _ _ _ _ _ _ _ qq1712 (Cash.Proof.right1 _ _ _ _ _ qq1713 qq1714) qq1715
   have qq1717 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1280000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq495) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 6400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps)))
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨640000, 0, 0⟩ qq1276) (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq475) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨3200000000, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq458) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq506) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8192, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq477) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 40960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq508) 1 Cash.Proof.eps)))))
   have qq1718 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq1686 qq1711 (Cash.Proof.left1 _ _ _ _ _ qq1716 qq1717)
   have qq1719 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq479
   have qq1720 := @Cash.Proof.aLeaf ℝ qq10 qq672 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1721 := @Cash.Proof.cLeaf ℝ qq10 qq672 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let qq1722 := Cash.Proof.pre (Cash.L.Lg qq479) 1 Cash.Proof.eps
   have qq1723 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1722)
   have qq1724 := Cash.L.sqLinked _ _ _ _ _ _ qq482 qq1719 qq683 qq1720 (Cash.Proof.left0 _ _ _ _ _ qq1721 qq1723)
   have qq1725 := @Cash.Proof.cLeaf ℝ qq10 qq1722 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1726 := Cash.Proof.both _ _ _ _ _ _ _ qq1721 qq1725 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1727 := Cash.L.negD _ _ 4 qq1726 (Cash.L.packD _ _ qq1724)
   have qq1728 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq672) rfl
   have qq1729 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq10 qq1722) rfl
   have qq1730 := Cash.Proof.mulL _ _ _ _ _ _ qq1728 qq1729 (@Cash.Proof.aj ℝ _ qq673 _)
   have qq1731 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq10 (⟨1, 0, 1⟩) rfl) qq1730 qq1727
   have qq1732 := @Cash.L.unpackD ℝ qq10 (Cash.Proof.node qq673 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1722)) Cash.Proof.Kind.eq qq1731
   have qq1733 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32768, 0⟩) (⟨0, 32768, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq672) rfl
   have qq1734 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32768, 0⟩) (⟨16384, 0, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq1722) rfl
   have qq1735 := Cash.Proof.mulL _ _ _ _ _ _ qq1733 qq1734 (@Cash.Proof.aj ℝ _ _ _)
   have qq1736 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨640000, 0, 0⟩ qq1276) (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq475) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨3200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq458) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq506) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨16384, 0, 0⟩ qq1722)
   have qq1737 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 32768, 0⟩ qq672) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨640000, 0, 0⟩ qq1276) (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq475) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨3200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq458) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq506) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨16384, 0, 0⟩ qq1722))
   have qq1738 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 32768, 0⟩ qq672) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨640000, 0, 0⟩ qq1276) (Cash.Proof.leaf ⟨4096, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq475) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨3200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq458) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq506) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨16384, 0, 0⟩ qq1722))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq460) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8192, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq477) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 40960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq508) 1 Cash.Proof.eps))))
   have qq1739 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1736 qq1737) qq1738
   have qq1740 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1280000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq495) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 6400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps)))
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 32768, 0⟩ qq672) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨640000, 0, 0⟩ qq1276) (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq475) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨3200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq458) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq506) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨16384, 0, 0⟩ qq1722))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps))
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8192, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq477) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 40960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq508) 1 Cash.Proof.eps)))))
   have qq1741 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq1718 (Cash.Proof.heqMul _ _ _ qq1732 qq1735) (Cash.Proof.left1 _ _ _ _ _ qq1739 qq1740)
   have qq1742 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨0, 475528396800000000, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 32768, 0⟩ qq672)
   have qq1743 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨2457600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨640000, 0, 0⟩ qq1276)
     (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq475) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨3200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq458) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq506) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨16384, 0, 0⟩ qq1722))
   have qq1744 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 32768, 0⟩ qq672) (Cash.Proof.leaf ⟨0, 475528396800000000, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2457600000000, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨640000, 0, 0⟩ qq1276) (Cash.Proof.leaf ⟨4096, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq475) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨3200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq458) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq506) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨16384, 0, 0⟩ qq1722)))
   have qq1745 := Cash.Proof.both _ _ _ _ _ _ _ qq1742 qq1743 qq1744
   have qq1746 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨0, 5120000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq498) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps))
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8192, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq477) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 40960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq508) 1 Cash.Proof.eps))))
   have qq1747 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 32768, 0⟩ qq672) (Cash.Proof.leaf ⟨0, 475528396800000000, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 156 Cash.Proof.eps))) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨2457600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
     ⟨640000, 0, 0⟩ qq1276) (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq475) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨3200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf
     ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq458) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq506) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨16384, 0, 0⟩ qq1722)))) (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8192, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq477) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 40960000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq508) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 5120000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq498) 1 Cash.Proof.eps)))
   have qq1748 := Cash.Proof.both _ _ _ _ _ _ _ qq1745 qq1746 qq1747
   have qq1749 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1280000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq495) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 6400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps)))
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 32768, 0⟩ qq672) (Cash.Proof.leaf ⟨0, 475528396800000000, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2457600000000, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨640000, 0, 0⟩ qq1276) (Cash.Proof.leaf ⟨4096, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq475) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨3200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq458) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq506) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨16384, 0, 0⟩ qq1722)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 128, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8192, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq477) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 40960000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq508) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 5120000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq498) 1 Cash.Proof.eps))))
   have qq1750 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq1643 qq1741 (Cash.Proof.right1 _ _ _ _ _ qq1748 qq1749)
   have qq1751 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨47156714869286361100000000, 0, 83332⟩) (⟨0, 475528396800000000, 83332⟩)
     (⟨47156714393757964300000000, 0, 83332⟩) rfl
   have qq1752 := @Cash.Proof.aLeaf ℝ qq10 qq672 (⟨37952, 0, 0⟩) (⟨0, 32768, 0⟩) (⟨5184, 0, 0⟩) rfl
   have qq1753 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨10240000, 0, 0⟩ qq1504) (Cash.Proof.leaf ⟨5184, 0, 0⟩ qq672)
   have qq1754 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ qq1504) (Cash.Proof.leaf ⟨5184, 0, 0⟩ qq672)) (Cash.Proof.leaf ⟨47156714393757964300000000, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have qq1755 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1752 qq1753) qq1751 qq1754
   have qq1756 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨2048, 0, 0⟩ qq1480) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ qq1504) (Cash.Proof.leaf ⟨5184, 0, 0⟩ qq672)) (Cash.Proof.leaf
     ⟨47156714393757964300000000, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have qq1757 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ qq1480) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ qq1504) (Cash.Proof.leaf ⟨5184, 0, 0⟩ qq672)) (Cash.Proof.leaf
     ⟨47156714393757964300000000, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨400000000, 0, 0⟩ qq579) (Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq450) 1 Cash.Proof.eps)))
   have qq1758 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1755 qq1756) qq1757
   have qq1759 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ qq1480) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ qq1504) (Cash.Proof.leaf ⟨5184, 0, 0⟩ qq672))
     (Cash.Proof.leaf ⟨47156714393757964300000000, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨400000000, 0, 0⟩ qq579) (Cash.Proof.leaf ⟨8, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq450) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq7 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2457600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨640000, 0, 0⟩ qq1276) (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq475) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨3200000000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq523) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq458) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq506) 1 Cash.Proof.eps))))
     (Cash.Proof.leaf ⟨16384, 0, 0⟩ qq1722)))
   have qq1760 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 10240000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps))
   have qq1761 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10240000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps)))
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8192, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq477) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 40960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq508) 1 Cash.Proof.eps)))
   have qq1762 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 16, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq452) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 5120000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq498) 1 Cash.Proof.eps))
   have qq1763 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10240000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq460) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8192, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq477) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 40960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq508) 1 Cash.Proof.eps))))
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 16, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq452) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 5120000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq498) 1 Cash.Proof.eps)))
   have qq1764 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1760 qq1761) qq1762 qq1763
   have qq1765 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ qq1480) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ qq1504) (Cash.Proof.leaf
     ⟨5184, 0, 0⟩ qq672)) (Cash.Proof.leaf ⟨47156714393757964300000000, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨400000000, 0, 0⟩ qq579)
     (Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq450) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq7 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2457600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨640000, 0, 0⟩ qq1276) (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq475) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨3200000000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq523) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq458) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq506) 1 Cash.Proof.eps))))
     (Cash.Proof.leaf ⟨16384, 0, 0⟩ qq1722)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10240000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq460) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8192, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq477) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 40960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq508) 1 Cash.Proof.eps))))
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 16, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq452) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 5120000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq498) 1 Cash.Proof.eps))))
   have qq1766 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1758 qq1759) qq1764 qq1765
   have qq1767 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 32686543929709909808926698, 83332⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1280000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq495) 1 Cash.Proof.eps))
   have qq1768 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 32686543929709909808926698, 83332⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1280000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq495) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨0, 6400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps))
   have qq1769 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 32686543929709909808926698, 83332⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1280000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq495) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨0, 6400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq882) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 800000000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq520) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 40000, 0⟩ qq670))) (Cash.Proof.leaf ⟨0, 10240000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)))
   have qq1770 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1767 qq1768) qq1769
   have qq1771 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 32686543929709909808926698, 83332⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1280000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq495) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 6400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq882) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 40000, 0⟩ qq670))) (Cash.Proof.leaf ⟨0, 10240000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ qq1480) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ qq1504) (Cash.Proof.leaf ⟨5184, 0, 0⟩ qq672)) (Cash.Proof.leaf
     ⟨47156714393757964300000000, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨400000000, 0, 0⟩ qq579) (Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq450) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 156 Cash.Proof.eps))) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨2457600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
     ⟨640000, 0, 0⟩ qq1276) (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq475) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨3200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf
     ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq458) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq506) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨16384, 0, 0⟩ qq1722)))) (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10240000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8192, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq477) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 40960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq508) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 16, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq452) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 5120000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq498) 1 Cash.Proof.eps)))))
   have qq1772 := Cash.Proof.both _ _ _ _ _ _ _ qq1770 qq1766 qq1771
   have qq1773 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq1611 qq1750 qq1772
   have qq1774 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq450) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1775 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq450) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1776 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq769)
   have qq1777 := Cash.L.sqLinked _ _ _ _ _ _ qq1588 qq767 qq747 qq1774 (Cash.Proof.left0 _ _ _ _ _ qq1775 qq1776)
   have qq1778 := Cash.Proof.both _ _ _ _ _ _ _ qq1775 qq771 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1779 := Cash.L.negD _ _ 4 qq1778 (Cash.L.packD _ _ qq1777)
   have qq1780 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq10 qq769) rfl
   have qq1781 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq1593 rfl
   have qq1782 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq450) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq769)
   have qq1783 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq10 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1781 qq1780 qq1782) qq1779
   have qq1784 := @Cash.L.unpackD ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq450) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq769)) Cash.Proof.Kind.eq qq1783
   have qq1785 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq769) rfl
   have qq1786 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) qq1593 rfl
   have qq1787 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq450) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ qq769)
   have qq1788 := Cash.Proof.heqMul _ _ _ qq1784 (Cash.Proof.mulL _ _ _ _ _ _ qq1786 qq1785 qq1787)
   have qq1789 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq504
   have qq1790 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq504) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1791 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq504) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1792 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps))
   have qq1793 := Cash.L.sqLinked _ _ _ _ _ _ qq1789 qq1506 qq608 qq1790 (Cash.Proof.left1 _ _ _ _ _ qq1791 qq1792)
   have qq1794 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10240000, 0, 0⟩) (⟨10240000, 0, 0⟩) qq1524 rfl
   have qq1795 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq504) 1 Cash.Proof.eps)
   have qq1796 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨10240000, 0, 0⟩) (⟨0, 20480000, 0⟩) qq1795 (@Eq.refl Bool true)
   have qq1797 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq504) 1 Cash.Proof.eps))
   have qq1798 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1793)) (Cash.Proof.mulL _ _ _ _ _ _ qq1794 qq1796 qq1797)
   have qq1799 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq467
   have qq1800 := @Cash.Proof.aLeaf ℝ qq10 qq1480 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1801 := @Cash.Proof.cLeaf ℝ qq10 qq1480 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let qq1802 := Cash.Proof.pre (Cash.L.Lg qq467) 1 Cash.Proof.eps
   have qq1803 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1802)
   have qq1804 := Cash.L.sqLinked _ _ _ _ _ _ qq1482 qq1799 qq707 qq1800 (Cash.Proof.left0 _ _ _ _ _ qq1801 qq1803)
   have qq1805 := @Cash.Proof.cLeaf ℝ qq10 qq1802 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1806 := Cash.Proof.both _ _ _ _ _ _ _ qq1801 qq1805 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1807 := Cash.L.negD _ _ 4 qq1806 (Cash.L.packD _ _ qq1804)
   have qq1808 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq1480) rfl
   have qq1809 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq10 qq1802) rfl
   have qq1810 := Cash.Proof.mulL _ _ _ _ _ _ qq1808 qq1809 (@Cash.Proof.aj ℝ _ _ _)
   have qq1811 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq10 (⟨1, 0, 1⟩) rfl) qq1810 qq1807
   have qq1812 := @Cash.L.unpackD ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1480) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1802)) Cash.Proof.Kind.eq qq1811
   have qq1813 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2048, 0⟩) (⟨0, 2048, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq1480) rfl
   have qq1814 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2048, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq1802) rfl
   have qq1815 := Cash.Proof.mulL _ _ _ _ _ _ qq1813 qq1814 (@Cash.Proof.aj ℝ _ _ _)
   have qq1816 := Cash.Proof.hadd _ _ _ _ _ qq1798 (Cash.Proof.heqMul _ _ _ qq1812 qq1815) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have qq1819 := fun (qq1817 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq769) qq353) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq342 qq767 qq768 (Cash.Proof.left0 _ _ _ _ _ qq770 qq348) _ _ 5 2 (@Cash.L.topD ℝ qq10 qq341)
     (Cash.L.refute _ _ qq749) qq766 (@Cash.L.negD ℝ _ _ _ 1 qq772 qq1817) rfl
   have qq1820 := Cash.L.negD _ _ _ qq772 (Cash.L.refute _ _ qq1819)
   have qq1821 := @Cash.L.unpackD ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq769) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq347)) Cash.Proof.Kind.ge qq1820
   have qq1822 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq769) rfl
   have qq1823 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq347) rfl
   have qq1824 := Cash.Proof.mulL _ _ _ _ _ _ qq1822 qq1823 (@Cash.Proof.aj ℝ _ _ _)
   have qq1825 := Cash.Proof.hmul _ _ _ _ _ qq1821 (@Cash.Proof.hpos ℝ qq10 (⟨4, 0, 0⟩) rfl) qq1824
   have qq1826 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq462) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1827 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq462) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1828 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps))
   have qq1829 := Cash.L.sqLinked _ _ _ _ _ _ qq811 qq1687 qq723 qq1826 (Cash.Proof.left0 _ _ _ _ _ qq1827 qq1828)
   have qq1830 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1831 := Cash.Proof.both _ _ _ _ _ _ _ qq1827 qq1830 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1832 := Cash.L.negD _ _ 4 qq1831 (Cash.L.packD _ _ qq1829)
   have qq1833 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq817 rfl
   have qq1834 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq1695 rfl
   have qq1835 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq462) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps))
   have qq1836 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq10 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1833 qq1834 qq1835) qq1832
   have qq1837 := @Cash.L.unpackD ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq462) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre
     (Cash.L.Lg qq460) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq qq1836
   have qq1838 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) qq817 rfl
   have qq1839 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 256, 0⟩) (⟨128, 0, 0⟩) qq1695 rfl
   have qq1840 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq462) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps))
   have qq1841 := Cash.Proof.heqMul _ _ _ qq1837 (Cash.Proof.mulL _ _ _ _ _ _ qq1838 qq1839 qq1840)
   have qq1842 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq1825 qq1841 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have qq1843 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq1802)) (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ qq347)
     (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps)))
   have qq1844 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 4, 0⟩ qq769) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq1802))
     (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ qq347) (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps))))
   have qq1845 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ qq769) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨1024, 0, 0⟩ qq1802)) (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ qq347) (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq504) 1 Cash.Proof.eps))
   have qq1846 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1843 qq1844) qq1845
   have qq1847 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq1480) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ qq769) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq502) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq1802)) (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ qq347) (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps))))) (Cash.Proof.leaf
     ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq504) 1 Cash.Proof.eps)))
   have qq1848 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq462) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq1480) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 4, 0⟩ qq769) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq1802)) (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ qq347)
     (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq504) 1 Cash.Proof.eps))))
   have qq1849 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1846 qq1847) qq1848
   have qq1850 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ qq1816 qq1842 qq1849
   have qq1851 := @Cash.Proof.aLeaf ℝ qq10 qq1722 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1852 := @Cash.Proof.cLeaf ℝ qq10 qq1722 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1853 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq477) 1 Cash.Proof.eps))
   have qq1854 := Cash.L.sqLinked _ _ _ _ _ _ qq1719 qq1659 qq687 qq1851 (Cash.Proof.left0 _ _ _ _ _ qq1852 qq1853)
   have qq1855 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq477) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1856 := Cash.Proof.both _ _ _ _ _ _ _ qq1852 qq1855 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1857 := Cash.L.negD _ _ 4 qq1856 (Cash.L.packD _ _ qq1854)
   have qq1858 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq1722) rfl
   have qq1859 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq1665 rfl
   have qq1860 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1722) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq477) 1 Cash.Proof.eps))
   have qq1861 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq10 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1858 qq1859 qq1860) qq1857
   have qq1862 := @Cash.L.unpackD ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1722) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq477) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq qq1861
   have qq1863 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16384, 0⟩) (⟨0, 16384, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq1722) rfl
   have qq1864 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16384, 0⟩) (⟨8192, 0, 0⟩) qq1665 rfl
   have qq1865 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 16384, 0⟩ qq1722) (Cash.Proof.leaf ⟨8192, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq477) 1 Cash.Proof.eps))
   have qq1866 := Cash.Proof.heqMul _ _ _ qq1862 (Cash.Proof.mulL _ _ _ _ _ _ qq1863 qq1864 qq1865)
   let qq1868 := Cash.Proof.node (Cash.Proof.node qq584 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1197)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq508) 1 Cash.Proof.eps))
   have qq1869 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1197) qq584
   have qq1870 := @Cash.Proof.cLeaf ℝ qq10 qq1197 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1871 := Cash.Proof.both _ _ _ _ _ _ _ qq578 qq1870 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1872 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq508) 1 Cash.Proof.eps))
   have qq1873 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq1194 qq575 qq1699 qq596 qq1869 (Cash.Proof.left0 _ _ _ _ _ qq1871 qq1872)
   have qq1874 := @Cash.L.weaken ℝ _ qq508 1 3 rfl (Cash.L.refute _ _ qq598)
   have qq1876 := fun (qq1867 : Cash.L.D qq1868 3) => Cash.L.orClash _ _ _ _ qq1873 qq1874 (@Cash.L.negD ℝ _ qq1868 _ 3 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ qq584 _ _ _ _ _ _ qq582 qq1200
     (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)) qq1867)
   have qq1877 := @Cash.L.unpackD ℝ qq10 qq1868 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1876)
   have qq1878 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 40960000, 0⟩) (⟨0, 40960000, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq1197) rfl
   have qq1879 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 40960000, 0⟩) (⟨0, 40960000, 0⟩) qq1117 rfl
   have qq1880 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 40960000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 40960000, 0⟩ qq1197)
   have qq1881 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 40960000, 0⟩) (⟨40960000, 0, 0⟩) qq1707 rfl
   have qq1882 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 40960000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 40960000, 0⟩ qq1197)) (Cash.Proof.leaf ⟨40960000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq508) 1 Cash.Proof.eps))
   have qq1883 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq1879 qq1878 qq1880) qq1881 qq1882
   have qq1884 := Cash.Proof.hadd _ _ _ _ _ qq1866 (Cash.Proof.heqMul _ _ _ qq1877 qq1883) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have qq1885 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq1480) (Cash.Proof.leaf ⟨0, 16384, 0⟩ qq1722)
   have qq1886 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq1802)) (Cash.Proof.node (Cash.Proof.leaf
     ⟨4, 0, 0⟩ qq347) (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨8192, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq477) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨40960000, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq508) 1 Cash.Proof.eps)))
   have qq1887 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 4, 0⟩ qq769) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨1024, 0, 0⟩ qq1802)) (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ qq347) (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨8192, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq477) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨40960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq508) 1 Cash.Proof.eps))))
   have qq1888 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ qq769) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq1802)) (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ qq347) (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨8192, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq477) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨40960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq508) 1 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq504) 1 Cash.Proof.eps))
   have qq1889 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1886 qq1887) qq1888
   have qq1890 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq1480) (Cash.Proof.leaf ⟨0, 16384, 0⟩ qq1722)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ qq769) (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq1802)) (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ qq347) (Cash.Proof.leaf ⟨128, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨8192, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq477) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨40960000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq508) 1 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq504) 1 Cash.Proof.eps)))
   have qq1891 := Cash.Proof.both _ _ _ _ _ _ _ qq1885 qq1889 qq1890
   have qq1892 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq462) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 40960000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps))
   have qq1893 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq462) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 40960000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨0, 40960000, 0⟩ qq1197)
   have qq1894 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq462) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 40960000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨0, 40960000, 0⟩ qq1197)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq1480) (Cash.Proof.leaf ⟨0, 16384, 0⟩ qq1722)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ qq769)
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq1802)) (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ qq347)
     (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨8192, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq477) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨40960000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq508) 1 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq504) 1 Cash.Proof.eps))))
   have qq1895 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1892 qq1893) qq1891 qq1894
   have qq1896 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq1850 qq1884 qq1895
   have qq1897 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq450) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq1480)
   have qq1898 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq1480) (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq450) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 16384, 0⟩ qq1722)
   have qq1899 := @Cash.Proof.cLeaf ℝ qq10 qq769 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have qq1900 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq1802)) (Cash.Proof.node
     (Cash.Proof.leaf ⟨4, 0, 0⟩ qq347) (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨8192, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq477) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨40960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq508) 1 Cash.Proof.eps))))
   have qq1901 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq1802)) (Cash.Proof.node
     (Cash.Proof.leaf ⟨4, 0, 0⟩ qq347) (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨8192, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq477) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨40960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq508) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq504) 1 Cash.Proof.eps))
   have qq1902 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1899 qq1900) qq1901
   have qq1903 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq1480) (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq450) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 16384, 0⟩ qq1722))
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq1802)) (Cash.Proof.node (Cash.Proof.leaf
     ⟨4, 0, 0⟩ qq347) (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨8192, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq477) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨40960000, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq508) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq504) 1 Cash.Proof.eps)))
   have qq1904 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1897 qq1898) qq1902 qq1903
   have qq1905 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq462) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 40960000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨0, 40960000, 0⟩ qq1197)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq1480) (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq450) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨0, 16384, 0⟩ qq1722)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq1802)) (Cash.Proof.node
     (Cash.Proof.leaf ⟨4, 0, 0⟩ qq347) (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨8192, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq477) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨40960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq508) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq504) 1 Cash.Proof.eps))))
   have qq1906 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq1788 qq1896 (Cash.Proof.right1 _ _ _ _ _ qq1904 qq1905)
   have qq1907 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq454) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1908 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq454) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1909 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq452) 1 Cash.Proof.eps))
   have qq1910 := Cash.L.sqLinked _ _ _ _ _ _ qq791 qq1587 qq739 qq1907 (Cash.Proof.left0 _ _ _ _ _ qq1908 qq1909)
   have qq1911 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq452) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1912 := Cash.Proof.both _ _ _ _ _ _ _ qq1908 qq1911 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1913 := Cash.L.negD _ _ 4 qq1912 (Cash.L.packD _ _ qq1910)
   have qq1914 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq796 rfl
   have qq1915 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq1595 rfl
   have qq1916 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq454) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq452) 1 Cash.Proof.eps))
   have qq1917 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq10 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1914 qq1915 qq1916) qq1913
   have qq1918 := @Cash.L.unpackD ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq454) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre
     (Cash.L.Lg qq452) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq qq1917
   have qq1919 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) qq796 rfl
   have qq1920 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32, 0⟩) (⟨16, 0, 0⟩) qq1595 rfl
   have qq1921 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq454) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨16, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq452) 1 Cash.Proof.eps))
   have qq1922 := Cash.Proof.heqMul _ _ _ qq1918 (Cash.Proof.mulL _ _ _ _ _ _ qq1919 qq1920 qq1921)
   have qq1923 := @Cash.Proof.aLeaf ℝ qq10 qq1504 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1924 := @Cash.Proof.cLeaf ℝ qq10 qq1504 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1925 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq498) 1 Cash.Proof.eps))
   have qq1926 := Cash.L.sqLinked _ _ _ _ _ _ qq1507 qq1612 qq616 qq1923 (Cash.Proof.left0 _ _ _ _ _ qq1924 qq1925)
   have qq1927 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq498) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1928 := Cash.Proof.both _ _ _ _ _ _ _ qq1924 qq1927 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1929 := Cash.L.negD _ _ 4 qq1928 (Cash.L.packD _ _ qq1926)
   have qq1930 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq1504) rfl
   have qq1931 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq1618 rfl
   have qq1932 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1504) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq498) 1 Cash.Proof.eps))
   have qq1933 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq10 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1930 qq1931 qq1932) qq1929
   have qq1934 := @Cash.L.unpackD ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1504) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq498) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq qq1933
   have qq1935 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10240000, 0⟩) (⟨0, 10240000, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq1504) rfl
   have qq1936 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 10240000, 0⟩) (⟨5120000, 0, 0⟩) qq1618 rfl
   have qq1937 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 10240000, 0⟩ qq1504) (Cash.Proof.leaf ⟨5120000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq498) 1 Cash.Proof.eps))
   have qq1938 := Cash.Proof.heqMul _ _ _ qq1934 (Cash.Proof.mulL _ _ _ _ _ _ qq1935 qq1936 qq1937)
   have qq1939 := Cash.Proof.hadd _ _ _ _ _ qq1922 qq1938 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   let qq1941 := Cash.Proof.node qq673 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1802) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps)))
   have qq1942 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1802) qq673
   have qq1943 := @Cash.Proof.cLeaf ℝ qq10 qq1802 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1944 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps))
   have qq1945 := Cash.Proof.both _ _ _ _ _ _ _ qq676 (Cash.Proof.left0 _ _ _ _ _ qq1943 qq1944) qq1944
   have qq1946 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq1799 qq482 qq1077 qq711 qq1942 qq1945
   have qq1947 := @Cash.L.weaken ℝ _ qq465 1 3 rfl (Cash.L.refute _ _ qq713)
   have qq1948 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1949 := Cash.Proof.both _ _ _ _ _ _ _ qq1805 qq1948 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1950 := Cash.Proof.both _ _ _ _ _ _ _ qq1491 qq1949 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1952 := fun (qq1940 : Cash.L.D qq1941 3) => Cash.L.orClash _ _ _ _ qq1946 qq1947 (Cash.L.negD _ _ _ qq1950 qq1940)
   have qq1953 := @Cash.L.unpackD ℝ qq10 qq1941 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1952)
   have qq1954 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq672) rfl
   have qq1955 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq1802) rfl
   have qq1956 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) qq1083 rfl
   have qq1957 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq1802) (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps))
   have qq1958 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq672) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq1802) (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps)))
   have qq1959 := Cash.Proof.mulL _ _ _ _ _ _ qq1954 (Cash.Proof.mulL _ _ _ _ _ _ qq1955 qq1956 qq1957) qq1958
   let qq1961 := Cash.Proof.node qq584 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq506) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq504) 1 Cash.Proof.eps)))
   have qq1962 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq506) 1 Cash.Proof.eps)) qq584
   have qq1963 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq506) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1964 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq504) 1 Cash.Proof.eps))
   have qq1965 := Cash.Proof.both _ _ _ _ _ _ _ qq578 (Cash.Proof.left0 _ _ _ _ _ qq1963 qq1964) qq1964
   have qq1966 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq1700 qq575 qq1789 qq604 qq1962 qq1965
   have qq1967 := @Cash.L.weaken ℝ _ qq504 1 3 rfl (Cash.L.refute _ _ qq606)
   have qq1968 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq506) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1969 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq504) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1970 := Cash.Proof.both _ _ _ _ _ _ _ qq1968 qq1969 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1971 := Cash.Proof.both _ _ _ _ _ _ _ qq582 qq1970 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1973 := fun (qq1960 : Cash.L.D qq1961 3) => Cash.L.orClash _ _ _ _ qq1966 qq1967 (Cash.L.negD _ _ _ qq1971 qq1960)
   have qq1974 := @Cash.L.unpackD ℝ qq10 qq1961 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1973)
   have qq1975 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20480000, 0⟩) (⟨0, 20480000, 0⟩) qq1117 rfl
   have qq1976 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20480000, 0⟩) (⟨0, 20480000, 0⟩) qq1705 rfl
   have qq1977 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 20480000, 0⟩) (⟨20480000, 0, 0⟩) qq1795 rfl
   have qq1978 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq506) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq504) 1 Cash.Proof.eps))
   have qq1979 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq506) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq504) 1 Cash.Proof.eps)))
   have qq1980 := Cash.Proof.mulL _ _ _ _ _ _ qq1975 (Cash.Proof.mulL _ _ _ _ _ _ qq1976 qq1977 qq1978) qq1979
   let qq1982 := Cash.Proof.node (Cash.Proof.node qq673 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq458) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps))
   have qq1983 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq458) 1 Cash.Proof.eps)) qq673
   have qq1984 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq458) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1985 := Cash.Proof.both _ _ _ _ _ _ _ qq676 qq1984 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1986 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps))
   have qq1987 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq1688 qq482 qq790 qq731 qq1983 (Cash.Proof.left0 _ _ _ _ _ qq1985 qq1986)
   have qq1988 := @Cash.L.weaken ℝ _ qq456 1 3 rfl (Cash.L.refute _ _ qq733)
   have qq1989 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq458) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1990 := Cash.Proof.both _ _ _ _ _ _ _ qq1491 qq1989 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1991 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1992 := Cash.Proof.both _ _ _ _ _ _ _ qq1990 qq1991 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq1994 := fun (qq1981 : Cash.L.D qq1982 3) => Cash.L.orClash _ _ _ _ qq1987 qq1988 (Cash.L.negD _ _ _ qq1992 qq1981)
   have qq1995 := @Cash.L.unpackD ℝ qq10 qq1982 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1994)
   have qq1996 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq672) rfl
   have qq1997 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) qq1693 rfl
   have qq1998 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 64, 0⟩ qq672) (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq458) 1 Cash.Proof.eps))
   have qq1999 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) qq798 rfl
   have qq2000 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ qq672) (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq458) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq456) 1 Cash.Proof.eps))
   have qq2001 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq1996 qq1997 qq1998) qq1999 qq2000
   have qq2002 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq506) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq458) 1 Cash.Proof.eps))
   have qq2003 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 64, 0⟩ qq672) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq458) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq506) 1 Cash.Proof.eps)))
   have qq2004 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq504) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps))
   have qq2005 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ qq672) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq458) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq506) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq504) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps)))
   have qq2006 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq2002 qq2003) qq2004 qq2005
   have qq2007 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ qq672) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq458) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq506) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq504) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps))))
   have qq2008 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1974 qq1980) (Cash.Proof.heqMul _ _ _ qq1995 qq2001) (Cash.Proof.left1 _ _ _ _ _ qq2006 qq2007)
   have qq2009 := @Cash.Proof.aLeaf ℝ qq10 qq672 (⟨0, 1024, 0⟩) (⟨0, 64, 0⟩) (⟨0, 1088, 0⟩) rfl
   have qq2010 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1088, 0⟩ qq672) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq458) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq506) 1 Cash.Proof.eps)))
   have qq2011 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq504) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps)))
   have qq2012 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq1802) (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨20480000, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq504) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps))))
   have qq2013 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1088, 0⟩ qq672) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq458) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 20480000, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq506) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq1802) (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps)) (Cash.Proof.node
     (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq504) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps)))))
   have qq2014 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq2009 qq2010) (Cash.Proof.left1 _ _ _ _ _ qq2011 qq2012) qq2013
   have qq2015 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1088, 0⟩ qq672) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq458) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq506) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq1802) (Cash.Proof.node (Cash.Proof.leaf
     ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq504) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq456) 1 Cash.Proof.eps))))))
   have qq2016 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ qq1953 qq1959) qq2008 (Cash.Proof.right1 _ _ _ _ _ qq2014 qq2015)
   have qq2017 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq2018 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq2019 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq487) 1 Cash.Proof.eps))
   have qq2020 := Cash.L.sqLinked _ _ _ _ _ _ qq996 qq1184 qq640 qq2017 (Cash.Proof.left0 _ _ _ _ _ qq2018 qq2019)
   have qq2021 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq487) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq2022 := Cash.Proof.both _ _ _ _ _ _ _ qq2018 qq2021 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2023 := Cash.L.negD _ _ 4 qq2022 (Cash.L.packD _ _ qq2020)
   have qq2024 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq1001 rfl
   have qq2025 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq1190 rfl
   have qq2026 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq487) 1 Cash.Proof.eps))
   have qq2027 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq10 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq2024 qq2025 qq2026) qq2023
   have qq2028 := @Cash.L.unpackD ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre
     (Cash.L.Lg qq487) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq qq2027
   have qq2029 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 320000, 0⟩) (⟨0, 320000, 0⟩) qq1001 rfl
   have qq2030 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 320000, 0⟩) (⟨160000, 0, 0⟩) qq1190 rfl
   have qq2031 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 320000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨160000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq487) 1 Cash.Proof.eps))
   have qq2032 := Cash.Proof.heqMul _ _ _ qq2028 (Cash.Proof.mulL _ _ _ _ _ _ qq2029 qq2030 qq2031)
   let qq2034 := Cash.Proof.node qq431 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq367)
   have qq2036 := fun (qq2033 : Cash.L.D qq2034 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq424 qq1227 (@Cash.Proof.ajs ℝ qq10 qq277 qq276) (@Cash.Proof.left1 ℝ _ qq431 _ qq373 _ qq431 qq368 (@Cash.Proof.azr ℝ _ qq431)) _ _ _ _
     (@Cash.L.topD ℝ qq10 qq278) (Cash.L.refute _ _ qq782) (Cash.L.refute _ _ qq315) qq2033 rfl
   have qq2037 := @Cash.L.unpackD ℝ qq10 qq2034 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq2036)
   have qq2038 := @Cash.Proof.aLeaf ℝ qq10 qq367 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq2039 := @Cash.Proof.cLeaf ℝ qq10 qq367 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq2040 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1087) 1 Cash.Proof.eps))
   have qq2041 := Cash.L.sqLinked _ _ _ _ _ _ qq1227 qq1088 qq404 qq2038 (Cash.Proof.left0 _ _ _ _ _ qq2039 qq2040)
   have qq2042 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq1087) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq2043 := Cash.Proof.both _ _ _ _ _ _ _ qq2039 qq2042 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2044 := Cash.L.negD _ _ 4 qq2043 (Cash.L.packD _ _ qq2041)
   have qq2045 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq367) rfl
   have qq2046 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq1097 rfl
   have qq2047 := @Cash.Proof.aj ℝ qq10 qq373 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq1087) 1 Cash.Proof.eps))
   have qq2048 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq10 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq2045 qq2046 qq2047) qq2044
   have qq2049 := @Cash.L.unpackD ℝ qq10 (Cash.Proof.node qq373 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq1087) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq qq2048
   have qq2050 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq367) rfl
   have qq2051 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) qq1097 rfl
   have qq2052 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨4, 0, 0⟩ qq367) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1087) 1 Cash.Proof.eps))
   have qq2053 := Cash.Proof.heqMul _ _ _ qq2049 (Cash.Proof.mulL _ _ _ _ _ _ qq2050 qq2051 qq2052)
   have qq2054 := @Cash.Proof.aLeaf ℝ qq10 qq367 (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨3, 0, 0⟩) rfl
   have qq2055 := Cash.Proof.left1 _ _ _ _ _ qq2054 (@Cash.Proof.aj ℝ _ qq431 _)
   have qq2056 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node qq431 (Cash.Proof.leaf ⟨3, 0, 0⟩ qq367)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1087) 1 Cash.Proof.eps))
   have qq2057 := Cash.Proof.hadd _ _ _ _ _ qq2037 qq2053 (Cash.Proof.right0 _ _ _ _ _ qq2055 qq2056)
   have qq2058 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq2032 qq2057 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ qq431 _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ qq431 _)) (@Cash.Proof.aj ℝ _ _ _)
     (@Cash.Proof.aj ℝ _ _ _))
   have qq2059 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 0⟩ qq367) (Cash.Proof.leaf ⟨0, 320000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq489) 1 Cash.Proof.eps)))
   have qq2060 := @Cash.Proof.aj ℝ qq10 qq431 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 0⟩ qq367) (Cash.Proof.leaf ⟨0, 320000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 20480000, 0⟩
     (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)))
   have qq2061 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq504) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨160000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq487) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1087) 1 Cash.Proof.eps)))
   have qq2062 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq1802) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf
     ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq504) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨160000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq487) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1087) 1 Cash.Proof.eps))))
   have qq2063 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1088, 0⟩ qq672) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq458) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 20480000, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq506) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq1802) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps))
     (Cash.Proof.node (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq504) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨160000, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq487) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1087) 1 Cash.Proof.eps)))))
   have qq2064 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq2061 qq2062) qq2063
   have qq2065 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node qq431 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 0⟩ qq367) (Cash.Proof.leaf ⟨0, 320000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1088, 0⟩ qq672) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq458) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq506) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq1802) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
     ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq504) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq456) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨160000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq487) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1087) 1 Cash.Proof.eps))))))
   have qq2066 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq2059 qq2060) qq2064 qq2065
   have qq2067 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ qq2016 qq2058 qq2066
   have qq2068 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq454) 1 Cash.Proof.eps)) qq431
   have qq2069 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node qq431 (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq454) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 0⟩ qq367) (Cash.Proof.leaf
     ⟨0, 320000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)))
   have qq2070 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 10240000, 0⟩ qq1504) (Cash.Proof.leaf ⟨0, 1088, 0⟩ qq672)
   have qq2071 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10240000, 0⟩ qq1504) (Cash.Proof.leaf ⟨0, 1088, 0⟩ qq672)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq458) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq506) 1 Cash.Proof.eps)))
   have qq2072 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨16, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq452) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨5120000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq498) 1 Cash.Proof.eps)))
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq504) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨160000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq487) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq1087) 1 Cash.Proof.eps))))
   have qq2073 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq1802) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨16, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq452) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨5120000, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq498) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨20480000, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq504) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨160000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq487) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1087) 1 Cash.Proof.eps)))))
   have qq2074 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10240000, 0⟩ qq1504) (Cash.Proof.leaf ⟨0, 1088, 0⟩ qq672)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq458) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq506) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq1802) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
     ⟨16, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq452) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨5120000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq498) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq465) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq504) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps))))
     (Cash.Proof.node (Cash.Proof.leaf ⟨160000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq487) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1087) 1 Cash.Proof.eps))))))
   have qq2075 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq2070 qq2071) (Cash.Proof.right1 _ _ _ _ _ qq2072 qq2073) qq2074
   have qq2076 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node qq431 (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq454) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 0⟩ qq367)
     (Cash.Proof.leaf ⟨0, 320000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.leaf ⟨0, 10240000, 0⟩ qq1504) (Cash.Proof.leaf ⟨0, 1088, 0⟩ qq672)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq458) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq506) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq1802) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨16, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq452) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨5120000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq498) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf
     ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq504) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨160000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq487) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1087) 1 Cash.Proof.eps)))))))
   have qq2077 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq2068 qq2069) qq2075 qq2076
   have qq2078 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ qq1939 qq2067 qq2077
   have qq2079 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq462) 1 Cash.Proof.eps)) (Cash.Proof.node qq431 (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq454) 1 Cash.Proof.eps)))
   have qq2080 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps) (⟨0, 40960000, 0⟩) (⟨0, 20480000, 0⟩) (⟨0, 61440000, 0⟩) rfl
   have qq2081 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 0⟩ qq367) (Cash.Proof.leaf ⟨0, 320000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 61440000, 0⟩ (Cash.Proof.pre
     (Real.log qq7) 1 Cash.Proof.eps))
   have qq2082 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node qq431 (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq454) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq462) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 0⟩ qq367) (Cash.Proof.leaf ⟨0, 320000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 61440000, 0⟩
     (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)))
   have qq2083 := Cash.Proof.both _ _ _ _ _ _ _ qq2079 (Cash.Proof.right1 _ _ _ _ _ qq2080 qq2081) qq2082
   have qq2084 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node qq431 (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq454) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq462) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 0⟩ qq367) (Cash.Proof.leaf ⟨0, 320000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 61440000, 0⟩
     (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 40960000, 0⟩ qq1197)
   have qq2085 := @Cash.Proof.cLeaf ℝ qq10 qq1802 (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
   have qq2086 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps))
   have qq2087 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ qq347) (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq460) 1 Cash.Proof.eps)))
   have qq2088 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq2085 qq2086) qq2087
   have qq2089 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ qq347) (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq460) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨8192, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq477) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨40960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq508) 1 Cash.Proof.eps)))
   have qq2090 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq504) 1 Cash.Proof.eps) (⟨0, 20480000, 0⟩) (⟨20480000, 0, 0⟩) rfl
   have qq2091 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps))
   have qq2092 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps))
   have qq2093 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq2090 qq2091) qq2092
   have qq2094 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps))) (Cash.Proof.node
     (Cash.Proof.leaf ⟨160000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq487) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1087) 1 Cash.Proof.eps)))
   have qq2095 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨16, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq452) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨5120000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq498) 1 Cash.Proof.eps)))
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf
     ⟨160000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq487) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1087) 1 Cash.Proof.eps))))
   have qq2096 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq2093 qq2094) qq2095
   have qq2097 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq2088 qq2089) qq2096 (@Cash.Proof.aj ℝ _ _ _)
   have qq2098 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq1480) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10240000, 0⟩ qq1504) (Cash.Proof.leaf ⟨0, 1088, 0⟩ qq672))
   have qq2099 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq1480) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10240000, 0⟩ qq1504) (Cash.Proof.leaf ⟨0, 1088, 0⟩ qq672))) (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq450) 1 Cash.Proof.eps))
   have qq2100 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨0, 16384, 0⟩ qq1722) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq458) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq506) 1 Cash.Proof.eps)))
   have qq2101 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq1480) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10240000, 0⟩ qq1504) (Cash.Proof.leaf ⟨0, 1088, 0⟩ qq672))) (Cash.Proof.leaf ⟨0, 8, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq450) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq458) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq506) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 16384, 0⟩ qq1722))
   have qq2102 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq2098 qq2099) qq2100 qq2101
   have qq2103 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq1480) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10240000, 0⟩ qq1504) (Cash.Proof.leaf ⟨0, 1088, 0⟩ qq672)))
     (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq450) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq458) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 20480000, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq506) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 16384, 0⟩ qq1722))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps))
     (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ qq347) (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨8192, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq477) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨40960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq508) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨16, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq452) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨5120000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq498) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq456) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨160000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq487) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1087) 1 Cash.Proof.eps))))))
   have qq2104 := Cash.Proof.both _ _ _ _ _ _ _ qq2102 qq2097 qq2103
   have qq2105 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq2083 qq2084) qq2104 (@Cash.Proof.aj ℝ _ _ _)
   have qq2106 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq1906 qq2078 qq2105
   have qq2107 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 32686543929709909808926698, 83332⟩ Cash.Proof.eps) (Cash.Proof.node qq431 (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq454) 1 Cash.Proof.eps)))
   have qq2108 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 32686543929709909808926698, 83332⟩ Cash.Proof.eps) (Cash.Proof.node qq431 (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq454) 1 Cash.Proof.eps))))
     (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq462) 1 Cash.Proof.eps))
   have qq2109 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 32686543929709909808926698, 83332⟩ Cash.Proof.eps) (Cash.Proof.node qq431 (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq454) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq462) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1280000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq495) 1 Cash.Proof.eps))
   have qq2110 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq2107 qq2108) qq2109
   have qq2111 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 32686543929709909808926698, 83332⟩ Cash.Proof.eps) (Cash.Proof.node qq431 (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq454) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq462) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1280000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq495) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨0, 6400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps))
   have qq2112 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq882) (Cash.Proof.leaf ⟨3, 0, 0⟩ qq367)
   have qq2113 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 320000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps))
   have qq2114 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 320000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨0, 40000, 0⟩ qq670)
   have qq2115 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq882) (Cash.Proof.leaf ⟨3, 0, 0⟩ qq367)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 800000000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq520) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 320000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 40000, 0⟩ qq670))
   have qq2116 := Cash.Proof.both _ _ _ _ _ _ _ qq2112 (Cash.Proof.left0 _ _ _ _ _ qq2113 qq2114) qq2115
   have qq2117 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps) (⟨0, 10240000, 0⟩) (⟨0, 61440000, 0⟩) (⟨0, 71680000, 0⟩) rfl
   have qq2118 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq882) (Cash.Proof.leaf ⟨3, 0, 0⟩ qq367)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 800000000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq520) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 320000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 40000, 0⟩ qq670))) (Cash.Proof.leaf ⟨0, 71680000, 0⟩ (Cash.Proof.pre
     (Real.log qq7) 1 Cash.Proof.eps))
   have qq2119 := Cash.Proof.both _ _ _ _ _ _ _ qq2116 qq2117 qq2118
   have qq2120 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq2110 qq2111) qq2119 (@Cash.Proof.aj ℝ _ _ _)
   have qq2121 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 32686543929709909808926698, 83332⟩ Cash.Proof.eps) (Cash.Proof.node qq431 (Cash.Proof.leaf
     ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq454) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq462) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1280000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq495) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨0, 6400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq882) (Cash.Proof.leaf ⟨3, 0, 0⟩ qq367)) (Cash.Proof.node
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 320000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 40000, 0⟩ qq670)))
     (Cash.Proof.leaf ⟨0, 71680000, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 40960000, 0⟩ qq1197)
   have qq2122 := @Cash.Proof.cLeaf ℝ qq10 qq1480 (⟨2048, 0, 0⟩) (⟨0, 2048, 0⟩) rfl
   have qq2123 := @Cash.Proof.cLeaf ℝ qq10 qq1504 (⟨10240000, 0, 0⟩) (⟨0, 10240000, 0⟩) rfl
   have qq2124 := @Cash.Proof.aLeaf ℝ qq10 qq672 (⟨5184, 0, 0⟩) (⟨0, 1088, 0⟩) (⟨4096, 0, 0⟩) rfl
   have qq2125 := Cash.Proof.both _ _ _ _ _ _ _ qq2123 qq2124 (@Cash.Proof.azl ℝ _ _)
   have qq2126 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨4096, 0, 0⟩ qq672) (Cash.Proof.leaf ⟨47156714393757964300000000, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have qq2127 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨4096, 0, 0⟩ qq672) (Cash.Proof.leaf ⟨47156714393757964300000000, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have qq2128 := Cash.Proof.both _ _ _ _ _ _ _ qq2122 (Cash.Proof.left0 _ _ _ _ _ qq2125 qq2126) qq2127
   have qq2129 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq450) 1 Cash.Proof.eps) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have qq2130 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨400000000, 0, 0⟩ qq579)
   have qq2131 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨4096, 0, 0⟩ qq672) (Cash.Proof.leaf ⟨47156714393757964300000000, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨400000000, 0, 0⟩ qq579)
   have qq2132 := Cash.Proof.both _ _ _ _ _ _ _ qq2128 (Cash.Proof.left1 _ _ _ _ _ qq2129 qq2130) qq2131
   have qq2133 := @Cash.Proof.cLeaf ℝ qq10 qq1722 (⟨16384, 0, 0⟩) (⟨0, 16384, 0⟩) rfl
   have qq2134 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq458) 1 Cash.Proof.eps) (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
   have qq2135 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq506) 1 Cash.Proof.eps) (⟨20480000, 0, 0⟩) (⟨0, 20480000, 0⟩) rfl
   have qq2136 := Cash.Proof.both _ _ _ _ _ _ _ qq2134 qq2135 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2137 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨640000, 0, 0⟩ qq1276) (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq475) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨3200000000, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps)))
   have qq2138 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq2136 qq2137) qq2133 qq2137
   have qq2139 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨2457600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨640000, 0, 0⟩ qq1276) (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq475) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨3200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps)))
   have qq2140 := Cash.Proof.both _ _ _ _ _ _ _ qq2132 (Cash.Proof.left1 _ _ _ _ _ qq2138 qq2139) (@Cash.Proof.aj ℝ _ _ _)
   have qq2141 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq502) 1 Cash.Proof.eps) (⟨0, 10240000, 0⟩) (⟨10240000, 0, 0⟩) rfl
   have qq2142 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq460) 1 Cash.Proof.eps) (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) rfl
   have qq2143 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨4, 0, 0⟩ qq347)
   have qq2144 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨4, 0, 0⟩ qq347)
   have qq2145 := Cash.Proof.both _ _ _ _ _ _ _ qq2141 (Cash.Proof.right1 _ _ _ _ _ qq2142 qq2143) qq2144
   have qq2146 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq477) 1 Cash.Proof.eps) (⟨0, 8192, 0⟩) (⟨8192, 0, 0⟩) rfl
   have qq2147 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq508) 1 Cash.Proof.eps) (⟨0, 40960000, 0⟩) (⟨40960000, 0, 0⟩) rfl
   have qq2148 := Cash.Proof.both _ _ _ _ _ _ _ qq2146 qq2147 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2149 := Cash.Proof.both _ _ _ _ _ _ _ qq2145 qq2148 qq2143
   have qq2150 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq452) 1 Cash.Proof.eps) (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
   have qq2151 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq498) 1 Cash.Proof.eps) (⟨0, 5120000, 0⟩) (⟨5120000, 0, 0⟩) rfl
   have qq2152 := Cash.Proof.both _ _ _ _ _ _ _ qq2150 qq2151 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2153 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps)))
     (Cash.Proof.node (Cash.Proof.leaf ⟨160000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq487) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1087) 1 Cash.Proof.eps))))
   have qq2154 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨4, 0, 0⟩ qq347) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq456) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨160000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq487) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1087) 1 Cash.Proof.eps))))
   have qq2155 := Cash.Proof.both _ _ _ _ _ _ _ qq2149 (Cash.Proof.right0 _ _ _ _ _ qq2152 qq2153) qq2154
   have qq2156 := Cash.Proof.both _ _ _ _ _ _ _ qq2140 qq2155 (@Cash.Proof.aj ℝ _ _ _)
   have qq2157 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq2120 qq2121) qq2156 (@Cash.Proof.aj ℝ _ _ _)
   have qq2158 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq1773 qq2106 qq2157
   have qq2159 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have qq2160 := @Cash.Proof.aLeaf ℝ qq10 Cash.Proof.eps (⟨32686543929709909808843365, 0, 83332⟩) (⟨0, 32686543929709909808926698, 83332⟩) (⟨0, 1, 0⟩) rfl
   have qq2161 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq454) 1 Cash.Proof.eps) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
   have qq2162 := Cash.Proof.both _ _ _ _ _ _ _ qq426 qq2161 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2163 := Cash.Proof.both _ _ _ _ _ _ _ qq2160 qq2162 qq2159
   have qq2164 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq462) 1 Cash.Proof.eps) (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) rfl
   have qq2165 := Cash.Proof.both _ _ _ _ _ _ _ qq2163 qq2164 qq2159
   have qq2166 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq495) 1 Cash.Proof.eps) (⟨1280000, 0, 0⟩) (⟨0, 1280000, 0⟩) rfl
   have qq2167 := Cash.Proof.both _ _ _ _ _ _ _ qq2165 qq2166 qq2159
   have qq2168 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps) (⟨6400000000, 0, 0⟩) (⟨0, 6400000000, 0⟩) rfl
   have qq2169 := Cash.Proof.both _ _ _ _ _ _ _ qq2167 qq2168 qq2159
   have qq2170 := @Cash.Proof.cLeaf ℝ qq10 qq882 (⟨2048, 0, 0⟩) (⟨0, 2048, 0⟩) rfl
   have qq2171 := @Cash.Proof.cLeaf ℝ qq10 qq367 (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
   have qq2172 := Cash.Proof.both _ _ _ _ _ _ _ qq2170 qq2171 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2173 := @Cash.Proof.cLeaf ℝ qq10 qq670 (⟨40000, 0, 0⟩) (⟨0, 40000, 0⟩) rfl
   have qq2174 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps) (⟨800000000, 0, 0⟩) (⟨0, 800000000, 0⟩) rfl
   have qq2175 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq489) 1 Cash.Proof.eps) (⟨320000, 0, 0⟩) (⟨0, 320000, 0⟩) rfl
   have qq2176 := Cash.Proof.both _ _ _ _ _ _ _ qq2174 qq2175 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2177 := Cash.Proof.both _ _ _ _ _ _ _ qq2176 qq2173 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2178 := Cash.Proof.both _ _ _ _ _ _ _ qq2172 qq2177 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2179 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps) (⟨71680000, 0, 0⟩) (⟨0, 71680000, 0⟩) rfl
   have qq2180 := Cash.Proof.both _ _ _ _ _ _ _ qq2178 qq2179 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2181 := Cash.Proof.both _ _ _ _ _ _ _ qq2169 qq2180 qq2159
   have qq2182 := @Cash.Proof.cLeaf ℝ qq10 qq1197 (⟨40960000, 0, 0⟩) (⟨0, 40960000, 0⟩) rfl
   have qq2183 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq147) 1 Cash.Proof.eps))
   have qq2184 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq147) 1 Cash.Proof.eps))
   have qq2185 := Cash.Proof.both _ _ _ _ _ _ _ qq2181 (Cash.Proof.left0 _ _ _ _ _ qq2182 qq2183) qq2184
   have qq2186 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2457600000000, 0⟩) (⟨2457600000000, 0, 0⟩) rfl
   have qq2187 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 156 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 2560000, 0⟩) (⟨2560000, 0, 0⟩) rfl
   have qq2188 := Cash.Proof.both _ _ _ _ _ _ _ qq2187 qq2186 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2189 := @Cash.Proof.cLeaf ℝ qq10 qq1276 (⟨0, 640000, 0⟩) (⟨640000, 0, 0⟩) rfl
   have qq2190 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq475) 1 Cash.Proof.eps) (⟨0, 4096, 0⟩) (⟨4096, 0, 0⟩) rfl
   have qq2191 := Cash.Proof.both _ _ _ _ _ _ _ qq2189 qq2190 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2192 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps) (⟨0, 3200000000, 0⟩) (⟨3200000000, 0, 0⟩) rfl
   have qq2193 := Cash.Proof.both _ _ _ _ _ _ _ qq2191 qq2192 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2194 := Cash.Proof.both _ _ _ _ _ _ _ qq2188 qq2193 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2195 := @Cash.Proof.cLeaf ℝ qq10 qq579 (⟨0, 400000000, 0⟩) (⟨400000000, 0, 0⟩) rfl
   have qq2196 := @Cash.Proof.cLeaf ℝ qq10 qq672 (⟨0, 4096, 0⟩) (⟨4096, 0, 0⟩) rfl
   have qq2197 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 47156714393757964300000000, 83332⟩) (⟨47156714393757964300000000, 0, 83332⟩) rfl
   have qq2198 := Cash.Proof.both _ _ _ _ _ _ _ qq2196 qq2197 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2199 := Cash.Proof.both _ _ _ _ _ _ _ qq2198 qq2195 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2200 := Cash.Proof.both _ _ _ _ _ _ _ qq2199 qq2194 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2201 := @Cash.Proof.cLeaf ℝ qq10 qq347 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have qq2202 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq465) 1 Cash.Proof.eps) (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) rfl
   have qq2203 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq456) 1 Cash.Proof.eps) (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) rfl
   have qq2204 := Cash.Proof.both _ _ _ _ _ _ _ qq2202 qq2203 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2205 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq487) 1 Cash.Proof.eps) (⟨0, 160000, 0⟩) (⟨160000, 0, 0⟩) rfl
   have qq2206 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq1087) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq2207 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq149)
   have qq2208 := Cash.Proof.both _ _ _ _ _ _ _ qq2205 (Cash.Proof.left1 _ _ _ _ _ qq2206 qq2207) qq427
   have qq2209 := Cash.Proof.both _ _ _ _ _ _ _ qq2204 qq2208 qq427
   have qq2210 := Cash.Proof.both _ _ _ _ _ _ _ qq2201 qq2209 qq427
   have qq2211 := Cash.Proof.both _ _ _ _ _ _ _ qq2200 qq2210 qq427
   have qq2212 := Cash.Proof.both _ _ _ _ _ _ _ qq2185 qq2211 (@Cash.Proof.aj ℝ _ _ _)
   have qq2214 := @Cash.Proof.cLeaf ℝ qq10 qq149 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq2215 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ qq110 qq1245 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)) qq2214 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2217 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq5 2 (Cash.Proof.pre qq136 2 (Cash.Proof.pre qq11 10 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq2218 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq142 2 (Cash.Proof.pre qq11 5 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq2219 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq5 2 (Cash.Proof.pre qq136 2 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq2220 := Cash.Proof.both _ _ _ _ _ _ _ qq2218 qq2219 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2221 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq142 10 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq2222 := Cash.Proof.both _ _ _ _ _ _ _ qq2220 qq2221 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2223 := Cash.Proof.both _ _ _ _ _ _ _ qq2217 qq2222 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2224 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq142 2 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq2225 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq142 2 (Cash.Proof.pre qq11 10 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq2226 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq5 2 (Cash.Proof.pre qq136 2 (Cash.Proof.pre qq11 5 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps)))) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq2227 := Cash.Proof.both _ _ _ _ _ _ _ qq2225 qq2226 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2228 := Cash.Proof.both _ _ _ _ _ _ _ qq2224 qq2227 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2229 := Cash.Proof.both _ _ _ _ _ _ _ qq2223 qq2228 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2230 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq142 1 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 (Cash.Proof.pre qq11 5 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))))) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have qq2231 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq142 1 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 (Cash.Proof.pre qq11 10 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps))))) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq2232 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq142 1 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq136 1 (Cash.Proof.pre qq7⁻¹ 2 Cash.Proof.eps)))) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq2233 := Cash.Proof.both _ _ _ _ _ _ _ qq2231 qq2232 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2234 := Cash.Proof.both _ _ _ _ _ _ _ qq2230 qq2233 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2235 := Cash.Proof.both _ _ _ _ _ _ _ qq2229 qq2234 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2239 := @Cash.Proof.hpos ℝ qq10 (⟨1016322521926597798100461, 0, 1041662499999⟩) rfl
   have qq2240 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1016322521926597798100461, 0, 1041662499999⟩) (⟨1016322521926597798100461, 0, 1041662499999⟩) (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps) rfl
   have qq2241 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1016322521926597798100461, 0, 1041662499999⟩) (⟨0, 117299475388665752, 83332⟩) qq98 rfl
   have qq2242 := Cash.Proof.mulL _ _ _ _ _ _ qq2240 qq2241 (@Cash.Proof.aj ℝ _ _ _)
   have qq2243 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨1016322521926597798100461, 0, 1041662499999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq425)
   have qq2244 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 117299475388665752, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq149)
   have qq2245 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨1016322521926597798100461, 0, 1041662499999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq425)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 117299475388665752, 83332⟩
     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq149))
   have qq2246 := Cash.Proof.both _ _ _ _ _ _ _ qq2243 qq2244 qq2245
   have qq2248 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) qq872 rfl
   have qq2249 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 0⟩) (⟨0, 32, 0⟩) qq874 rfl
   have qq2250 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨16, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps))
   have qq2251 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq871)) (Cash.Proof.mulL _ _ _ _ _ _ qq2248 qq2249 qq2250)
   have qq2253 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨16, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq14)
   have qq2254 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨16, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq14))
   have qq2255 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) qq133
   have qq2256 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨16, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq14)))
     (Cash.Proof.node qq133 (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)))
   have qq2257 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq2253 qq2254) qq2255 qq2256
   have qq2258 := @Cash.Proof.aLeaf ℝ qq10 Cash.Proof.eps (⟨1016322521926597798100461, 0, 1041662499999⟩) (⟨1, 0, 0⟩) (⟨1016322521927639460600461, 0, 1041662499999⟩) rfl
   have qq2259 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨1016322521927639460600461, 0, 1041662499999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq425)
   have qq2260 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨1016322521927639460600461, 0, 1041662499999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq425)) (Cash.Proof.node (Cash.Proof.leaf ⟨16, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq525) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq14))
   have qq2261 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq2258 qq2259) qq2260
   have qq2262 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1016322521927639460600461, 0, 1041662499999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq425)) (Cash.Proof.node (Cash.Proof.leaf ⟨16, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq14))) (Cash.Proof.node qq133 (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)))
   have qq2263 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1016322521927639460600461, 0, 1041662499999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq425)) (Cash.Proof.node (Cash.Proof.leaf
     ⟨16, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq14))) (Cash.Proof.node qq133 (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)))) (Cash.Proof.node
     (Cash.Proof.leaf ⟨0, 117299475388665752, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq149))
   have qq2264 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq2261 qq2262) qq2263
   let qq2267 := Cash.Proof.node (Cash.Proof.node qq133 qq934) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps))
   have qq2268 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq23
   have qq2269 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps)) qq79
   have qq2270 := Cash.Proof.left1 _ _ _ _ _ qq931 (@Cash.Proof.azr ℝ qq10 qq133)
   have qq2271 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq2272 := Cash.Proof.both _ _ _ _ _ _ _ qq2270 qq2271 (@Cash.Proof.azr ℝ qq10 qq133)
   have qq2273 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq2268 qq28 qq19 qq384 qq2269 qq2272
   have qq2274 := @Cash.L.weaken ℝ _ qq12 1 3 rfl (Cash.L.refute _ _ qq89)
   have qq2275 := fun (qq2266 : Cash.L.D qq2267 3) => Cash.L.orClash _ _ _ _ qq2273 qq2274 qq2266
   have qq2276 := @Cash.L.unpackD ℝ qq10 qq2267 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq2275)
   have qq2277 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq16) rfl
   have qq2278 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq78) rfl
   have qq2279 := Cash.Proof.mulL _ _ _ _ _ _ qq2277 qq2278 (@Cash.Proof.aj ℝ _ _ qq79)
   have qq2280 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps)
   have qq2281 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq2280 (@Eq.refl Bool true)
   have qq2282 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq16) qq79) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps))
   have qq2283 := Cash.Proof.heqMul _ _ _ qq2276 (Cash.Proof.mulL _ _ _ _ _ _ qq2279 qq2281 qq2282)
   have qq2284 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) qq874 rfl
   have qq2285 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) qq978 rfl
   have qq2286 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq907) 1 Cash.Proof.eps))
   have qq2287 := Cash.Proof.hmul _ _ _ _ _ qq975 (@Cash.Proof.hpos ℝ qq10 (⟨32, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq2284 qq2285 qq2286)
   have qq2288 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) qq988 rfl
   have qq2289 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) qq990 rfl
   have qq2290 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq517 8 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq2291 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq987)) (Cash.Proof.mulL _ _ _ _ _ _ qq2288 qq2289 qq2290)
   have qq2292 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps))
   have qq2293 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq907) 1 Cash.Proof.eps))
   have qq2294 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq907) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq517 8 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq2295 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq2292 qq2293) qq2294
   have qq2296 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq2287 qq2291 qq2295
   have qq2297 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq907) 1 Cash.Proof.eps) (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have qq2298 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)))
   have qq2299 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq517 8 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq2300 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq2297 qq2298) qq2299
   have qq2301 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq517 8 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps))
   have qq2302 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) qq978 rfl
   have qq2303 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨32, 0, 0⟩) (⟨0, 64, 0⟩) qq1039 rfl
   have qq2304 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq907) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps))
   have qq2305 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1037)) (Cash.Proof.mulL _ _ _ _ _ _ qq2302 qq2303 qq2304)
   have qq2306 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq2296 qq2305 (Cash.Proof.right0 _ _ _ _ _ qq2300 qq2301)
   have qq2307 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq16) (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq520) 1 Cash.Proof.eps)))
   have qq2308 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq16) (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq520) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq517 8 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq2309 := @Cash.Proof.aj ℝ qq10 qq79 (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps))
   have qq2310 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq16) (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq517 8 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.node qq79
     (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps)))
   have qq2311 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq2307 qq2308) qq2309 qq2310
   have qq2312 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq16) (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq517 8 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.node qq79
     (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps))
   have qq2313 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq2283 qq2306 (Cash.Proof.left0 _ _ _ _ _ qq2311 qq2312)
   have qq2314 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) qq990 rfl
   have qq2315 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) qq1108 rfl
   have qq2316 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq517 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq523) 1 Cash.Proof.eps))
   have qq2317 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1106)) (Cash.Proof.mulL _ _ _ _ _ _ qq2314 qq2315 qq2316)
   have qq2318 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq517 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) qq584
   have qq2319 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq579)
   have qq2320 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq517 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) qq584) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 1, 0⟩ qq579) (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps)))
   have qq2321 := Cash.Proof.both _ _ _ _ _ _ _ qq2318 qq2319 qq2320
   have qq2322 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq78) rfl
   have qq2323 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) qq1128 rfl
   have qq2324 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq78)
   have qq2325 := Cash.Proof.hmul _ _ _ _ _ qq1125 (@Cash.Proof.hpos ℝ qq10 (⟨1024, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq2323 qq2322 qq2324)
   have qq2326 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq517 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) qq584) (Cash.Proof.leaf ⟨1024, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps))
   have qq2327 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq517 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) qq584) (Cash.Proof.leaf
     ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq78)
   have qq2328 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq517 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) qq584)
     (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq78)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq579) (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq523) 1 Cash.Proof.eps)))
   have qq2329 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq2326 qq2327) qq2328
   have qq2330 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hadd _ _ _ _ _ qq2317 qq1115 qq2321) qq2325 qq2329
   have qq2331 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq517 8 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have qq2332 := Cash.Proof.right0 _ _ _ _ _ qq2331 (@Cash.Proof.azl ℝ qq10 qq584)
   have qq2333 := @Cash.Proof.aj ℝ qq10 qq584 (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps))
   have qq2334 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq16) (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq520) 1 Cash.Proof.eps)))) (Cash.Proof.node qq584 (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps)))
   have qq2335 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq2332 qq2333) qq2334
   have qq2336 := @Cash.Proof.aLeaf ℝ qq10 qq78 (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1023, 0⟩) rfl
   have qq2337 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1023, 0⟩ qq78) (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps))
   have qq2338 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq16) (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)))) (Cash.Proof.node qq584 (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1023, 0⟩ qq78) (Cash.Proof.leaf
     ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps)))
   have qq2339 := Cash.Proof.both _ _ _ _ _ _ _ qq2335 (Cash.Proof.left0 _ _ _ _ _ qq2336 qq2337) qq2338
   have qq2340 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps))
   have qq2341 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq579) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq23) 1 Cash.Proof.eps)))
   have qq2342 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq16) (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)))) (Cash.Proof.node qq584 (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1023, 0⟩ qq78)
     (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq579) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps))))
   have qq2343 := Cash.Proof.both _ _ _ _ _ _ _ qq2339 (Cash.Proof.right1 _ _ _ _ _ qq2340 qq2341) qq2342
   have qq2344 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq2313 qq2330 qq2343
   have qq2345 := @Cash.Proof.cLeaf ℝ qq10 qq16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq2346 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq527) 1 Cash.Proof.eps) (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have qq2347 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps))
   have qq2348 := Cash.Proof.both _ _ _ _ _ _ _ qq2345 (Cash.Proof.right0 _ _ _ _ _ qq2346 qq2347) qq2347
   have qq2349 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)) (Cash.Proof.node qq584 (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps)))
   have qq2350 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1016322521927639460600461, 0, 1041662499999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq425)) (Cash.Proof.node (Cash.Proof.leaf ⟨16, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq14))) (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)) (Cash.Proof.node qq584 (Cash.Proof.leaf
     ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps))))
   have qq2351 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq2348 qq2349) qq2350
   have qq2352 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1016322521927639460600461, 0, 1041662499999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq425)) (Cash.Proof.node (Cash.Proof.leaf
     ⟨16, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq14))) (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)) (Cash.Proof.node qq584 (Cash.Proof.leaf
     ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1023, 0⟩ qq78) (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps)))
   have qq2353 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 117299475388665752, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq579)
   have qq2354 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 117299475388665752, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq579))
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps)))
   have qq2355 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 117299475388665752, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨0, 1, 0⟩ qq579)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq149)
   have qq2356 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq2353 qq2354) qq2355
   have qq2357 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1016322521927639460600461, 0, 1041662499999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq425)) (Cash.Proof.node
     (Cash.Proof.leaf ⟨16, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq14))) (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)) (Cash.Proof.node qq584
     (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1023, 0⟩ qq78) (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps))))
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 117299475388665752, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq579))
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq149))
   have qq2358 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq2351 qq2352) qq2356 qq2357
   have qq2360 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) qq1218 rfl
   have qq2361 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨128, 0, 0⟩) (⟨0, 256, 0⟩) qq1220 rfl
   have qq2362 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq914) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps))
   have qq2363 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1217)) (Cash.Proof.mulL _ _ _ _ _ _ qq2360 qq2361 qq2362)
   have qq2364 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1024, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq1260) rfl
   have qq2365 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) qq1128 rfl
   have qq2366 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1024, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨512, 0, 0⟩ qq1260)
   have qq2367 := Cash.Proof.heqMul _ _ _ qq1270 (Cash.Proof.mulL _ _ _ _ _ _ qq2365 qq2364 qq2366)
   have qq2368 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq914) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨512, 0, 0⟩ qq1260)
   have qq2369 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq914) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨512, 0, 0⟩ qq1260)) (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq916) 1 Cash.Proof.eps))
   have qq2370 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1024, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq914) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨512, 0, 0⟩ qq1260)) (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps)))
   have qq2371 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq2368 qq2369) qq2370
   have qq2372 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1019, 0, 0⟩) (⟨1019, 0, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq78) rfl
   have qq2373 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨1019, 0, 0⟩) (⟨0, 6114, 0⟩) qq98 rfl
   have qq2374 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨1019, 0, 0⟩) (⟨0, 6114, 0⟩) qq1316 rfl
   have qq2375 := Cash.Proof.mulL _ _ _ _ _ _ qq2373 qq2374 (@Cash.Proof.aj ℝ _ _ _)
   have qq2376 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨1019, 0, 0⟩ qq78) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6114, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨0, 6114, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have qq2377 := Cash.Proof.hmul _ _ _ _ _ qq1313 (@Cash.Proof.hpos ℝ qq10 (⟨1019, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq2372 qq2375 qq2376)
   have qq2378 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq1260) rfl
   have qq2379 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 512, 0⟩) (⟨256, 0, 0⟩) qq1220 rfl
   have qq2380 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 512, 0⟩ qq1260) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps))
   have qq2381 := Cash.Proof.heqMul _ _ _ qq1357 (Cash.Proof.mulL _ _ _ _ _ _ qq2378 qq2379 qq2380)
   have qq2382 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨1019, 0, 0⟩ qq78) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps))
   have qq2383 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 512, 0⟩ qq1260) (Cash.Proof.node (Cash.Proof.leaf ⟨1019, 0, 0⟩ qq78) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps)))
   have qq2384 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 512, 0⟩ qq1260) (Cash.Proof.node (Cash.Proof.leaf ⟨1019, 0, 0⟩ qq78) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps))))
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6114, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 6114, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have qq2385 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq2382 qq2383) qq2384
   have qq2386 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq2377 qq2381 qq2385
   have qq2387 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) qq582
   have qq2388 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Real.log qq7⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq2389 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq10 (Real.log qq7⁻¹)) qq2388
   have qq2390 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq7⁻¹) 1 Cash.Proof.eps))
   have qq2391 := Cash.Proof.normSub _ _ _ _ _ qq2387 qq2389 qq2390
   have qq2392 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq2391 (And.right (And.right (Cash.L.Rules.inv qq7)))
   have qq2393 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Real.log qq7⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq2394 := Cash.Proof.both _ _ _ _ _ _ _ qq578 qq2393 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2395 := Cash.L.negD _ _ 4 qq2394 (Cash.L.packD _ _ qq2392)
   let qq2396 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Real.log qq7⁻¹) 1 Cash.Proof.eps)
   have qq2397 := @Cash.L.unpackD ℝ qq10 (Cash.Proof.node qq584 qq2396) Cash.Proof.Kind.eq qq2395
   have qq2398 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq1117 rfl
   have qq2399 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Real.log qq7⁻¹) 1 Cash.Proof.eps)
   have qq2400 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq2399 (@Eq.refl Bool true)
   have qq2401 := Cash.Proof.heqMul _ _ _ qq2397 (Cash.Proof.mulL _ _ _ _ _ _ qq2398 qq2400 qq2390)
   have qq2402 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) qq1218 rfl
   have qq2403 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 128, 0⟩) (⟨64, 0, 0⟩) qq1039 rfl
   have qq2404 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq914) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps))
   have qq2405 := Cash.Proof.heqMul _ _ _ qq1387 (Cash.Proof.mulL _ _ _ _ _ _ qq2402 qq2403 qq2404)
   have qq2406 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq7⁻¹) 1 Cash.Proof.eps))
   have qq2407 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq914) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq7⁻¹) 1 Cash.Proof.eps)))
   have qq2408 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq914) 1 Cash.Proof.eps)) (Cash.Proof.node
     (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq7⁻¹) 1 Cash.Proof.eps))))
   have qq2409 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq2406 qq2407) qq2408
   have qq2410 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨0, 512, 0⟩ qq1260) (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq914) 1 Cash.Proof.eps))
   have qq2411 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨1019, 0, 0⟩ qq78) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq912) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq7⁻¹) 1 Cash.Proof.eps)))
   have qq2412 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq914) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 512, 0⟩ qq1260)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
     ⟨1019, 0, 0⟩ qq78) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
     (Cash.Proof.pre (Real.log qq7⁻¹) 1 Cash.Proof.eps))))
   have qq2413 := Cash.Proof.both _ _ _ _ _ _ _ qq2410 qq2411 qq2412
   have qq2414 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq914) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨0, 512, 0⟩ qq1260)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1019, 0, 0⟩ qq78) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq7⁻¹) 1 Cash.Proof.eps)))))
   have qq2415 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq914) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 512, 0⟩ qq1260)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1019, 0, 0⟩ qq78) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps)))
     (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq7⁻¹) 1 Cash.Proof.eps)))))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6114, 0⟩
     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 6114, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have qq2416 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq2413 qq2414) qq2415
   have qq2417 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq2386 (Cash.Proof.hadd _ _ _ _ _ qq2405 qq2401 qq2409) qq2416
   have qq2418 := @Cash.Proof.cLeaf ℝ qq10 qq1260 (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) rfl
   have qq2419 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq914) 1 Cash.Proof.eps) (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) rfl
   have qq2420 := Cash.Proof.both _ _ _ _ _ _ _ qq2419 qq2418 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2421 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq916) 1 Cash.Proof.eps) (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
   have qq2422 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨1019, 0, 0⟩ qq78)
   have qq2423 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨1019, 0, 0⟩ qq78) (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
     (Real.log qq7⁻¹) 1 Cash.Proof.eps)))
   have qq2424 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq2421 qq2422) qq2423
   have qq2425 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨1019, 0, 0⟩ qq78) (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
     (Real.log qq7⁻¹) 1 Cash.Proof.eps))))
   have qq2426 := Cash.Proof.both _ _ _ _ _ _ _ qq2420 qq2424 qq2425
   have qq2427 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨0, 1024, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps))
   have qq2428 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1024, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps))) (Cash.Proof.node
     (Cash.Proof.leaf ⟨1019, 0, 0⟩ qq78) (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq7⁻¹) 1 Cash.Proof.eps))))
   have qq2429 := Cash.Proof.both _ _ _ _ _ _ _ qq2427 qq2426 qq2428
   have qq2430 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1024, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps)))
     (Cash.Proof.node (Cash.Proof.leaf ⟨1019, 0, 0⟩ qq78) (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq7⁻¹) 1 Cash.Proof.eps)))))
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6114, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 6114, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have qq2431 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hadd _ _ _ _ _ qq2363 qq2367 qq2371) qq2417 (Cash.Proof.right0 _ _ _ _ _ qq2429 qq2430)
   have qq2432 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq920) 1 Cash.Proof.eps) (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
   have qq2433 := Cash.Proof.both _ _ _ _ _ _ _ qq582 qq2432 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2434 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps))
   have qq2435 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1016322521927639460600461, 0, 1041662499999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq425)) (Cash.Proof.node (Cash.Proof.leaf ⟨16, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq14))) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps))
   have qq2436 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq2433 qq2434) qq2435
   have qq2437 := @Cash.Proof.aLeaf ℝ qq10 qq78 (⟨0, 1023, 0⟩) (⟨1019, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have qq2438 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq912) 1 Cash.Proof.eps) (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) rfl
   have qq2439 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq7⁻¹) 1 Cash.Proof.eps))
   have qq2440 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 4, 0⟩ qq78) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq7⁻¹) 1 Cash.Proof.eps))
   have qq2441 := Cash.Proof.both _ _ _ _ _ _ _ qq2437 (Cash.Proof.right0 _ _ _ _ _ qq2438 qq2439) qq2440
   have qq2442 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1016322521927639460600461, 0, 1041662499999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq425)) (Cash.Proof.node (Cash.Proof.leaf
     ⟨16, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq14))) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ qq78)
     (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq7⁻¹) 1 Cash.Proof.eps)))
   have qq2443 := Cash.Proof.both _ _ _ _ _ _ _ qq2436 qq2441 qq2442
   have qq2444 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 117299475388665752, 83332⟩) (⟨0, 6114, 0⟩) (⟨0, 117299475898163714, 83332⟩) rfl
   have qq2445 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 117299475898163714, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq579)
   have qq2446 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨0, 6114, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have qq2447 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 117299475898163714, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq579))
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6114, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps))))
   have qq2448 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq2444 qq2445) qq2446 qq2447
   have qq2449 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 117299475898163714, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨0, 1, 0⟩ qq579)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6114, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq523) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq149)
   have qq2450 := Cash.Proof.both _ _ _ _ _ _ _ qq2443 (Cash.Proof.left0 _ _ _ _ _ qq2448 qq2449) (@Cash.Proof.aj ℝ _ _ _)
   have qq2452 := @Cash.Proof.hpos ℝ qq10 (⟨1016322521928681123100461, 0, 1041662499999⟩) rfl
   have qq2453 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1016322521928681123100461, 0, 1041662499999⟩) (⟨0, 1016322521928681123100461, 1041662499999⟩) (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps) rfl
   have qq2454 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1016322521928681123100461, 0, 1041662499999⟩) (⟨117299477081179916, 0, 83332⟩) qq98 rfl
   have qq2455 := Cash.Proof.mulL _ _ _ _ _ _ qq2453 qq2454 (@Cash.Proof.aj ℝ _ _ _)
   have qq2456 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq579) rfl
   have qq2457 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) qq988 rfl
   have qq2458 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq579)
   have qq2459 := Cash.Proof.heqMul _ _ _ qq1582 (Cash.Proof.mulL _ _ _ _ _ _ qq2457 qq2456 qq2458)
   have qq2460 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1016322521928681123100461, 1041662499999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps))
   have qq2461 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨117299477081179916, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq579)
   have qq2462 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1016322521928681123100461, 1041662499999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps))) (Cash.Proof.node
     (Cash.Proof.leaf ⟨117299477081179916, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq579))
   have qq2463 := Cash.Proof.both _ _ _ _ _ _ _ qq2460 qq2461 qq2462
   have qq2464 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq1552 qq2452 qq2455) qq2459 qq2463
   let qq2466 := Cash.Proof.node qq140 qq143
   let qq2467 := Cash.Proof.pre (Cash.L.Lg qq2466) 1 Cash.Proof.eps
   let qq2468 := Cash.Proof.node qq15 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq146) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq2467))
   have qq2469 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq2466
   have qq2470 := @Cash.Proof.aj ℝ qq10 qq15 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq2467)
   have qq2471 := @Cash.Proof.cLeaf ℝ qq10 qq14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq2472 := @Cash.Proof.cLeaf ℝ qq10 qq2467 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq2473 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq146)
   have qq2474 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq146)
   have qq2475 := Cash.Proof.both _ _ _ _ _ _ _ qq2471 (Cash.Proof.left1 _ _ _ _ _ qq2472 qq2473) qq2474
   have qq2476 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq18 qq2469 qq154 qq401 qq2470 qq2475
   have qq2480 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq10 qq7))
   have qq2488 := fun (qq2485 : qq7 ≤ 0) => have qq2486 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ qq7 _ _ _ (@Cash.Proof.normZero ℝ qq10) (@Cash.Proof.normNeg ℝ _ qq7 _ _
     (@Cash.Proof.normAtom ℝ qq10 qq7) qq572) (@Cash.Proof.azl ℝ _ _)) qq2485 :); have qq2487 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ qq2486) (@Cash.L.negD ℝ _ _ _ 1 qq572 (Cash.L.refute _ _ qq588)) :); (Cash.L.botD _ qq2487 :)
   have qq2489 := fun (qq2479 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ qq137) 6) => have qq2484 := (fun (qq2481 : 0 < qq7⁻¹) => have qq2482 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _
     (@Cash.Proof.normAtom ℝ _ _) qq318 (@Cash.Proof.azr ℝ _ _)) qq2481 :); have qq2483 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ qq2482) qq2479 :); (Cash.L.botD _ qq2483 :) :); (Or.elim (And.left qq2480) qq2484 qq2488 :)
   have qq2491 := fun (qq2478 : Cash.L.D qq2466 6) => Cash.L.Product.conflict _ _ _ qq392 _ _ _ (Cash.L.refute _ _ qq785) (Cash.L.refute _ _ qq2489) qq2478 rfl
   have qq2493 := fun (qq2477 : Cash.L.D qq145 6) => Cash.L.Product.conflict _ _ _ qq401 _ _ _ (Cash.L.refute _ _ qq130) (Cash.L.refute _ _ qq2491) qq2477 rfl
   have qq2494 := @Cash.L.weaken ℝ _ qq145 1 3 rfl (Cash.L.refute _ _ qq2493)
   have qq2495 := @Cash.Proof.cLeaf ℝ qq10 qq14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq2496 := @Cash.Proof.cLeaf ℝ qq10 qq146 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq2497 := @Cash.Proof.cLeaf ℝ qq10 qq2467 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq2498 := Cash.Proof.both _ _ _ _ _ _ _ qq2496 qq2497 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2499 := Cash.Proof.both _ _ _ _ _ _ _ qq2495 qq2498 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2501 := fun (qq2465 : Cash.L.D qq2468 3) => Cash.L.orClash _ _ _ _ qq2476 qq2494 (Cash.L.negD _ _ _ qq2499 qq2465)
   have qq2502 := @Cash.L.unpackD ℝ qq10 qq2468 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq2501)
   have qq2503 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨6114, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq146)
   have qq2504 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1183016202, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨6114, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq146))
   have qq2505 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1183016202, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨6114, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq146))) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq2467)
   have qq2506 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq2503 qq2504) qq2505
   have qq2507 := @Cash.Proof.aj ℝ qq10 qq15 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1183016202, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node
     (Cash.Proof.leaf ⟨6114, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq146))) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq2467))
   have qq2508 := @Cash.Proof.hpos ℝ qq10 (⟨1183016202, 0, 83332⟩) rfl
   have qq2509 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1183016202, 0, 83332⟩) (⟨0, 1183016202, 83332⟩) qq98 rfl
   have qq2510 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 193492⟩) (⟨1183016202, 0, 83332⟩) (⟨6114, 0, 0⟩) qq1316 rfl
   have qq2511 := Cash.Proof.mulL _ _ _ _ _ _ qq2509 qq2510 (@Cash.Proof.aj ℝ _ _ _)
   have qq2512 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq1638 qq2508 qq2511) qq2502 (Cash.Proof.right1 _ _ _ _ _ qq2506 qq2507)
   have qq2513 := @Cash.L.linkAtom ℝ qq10 Cash.L.Rules.realLaw qq25
   have qq2514 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq25) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq2515 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq25) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq2516 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps))
   have qq2517 := Cash.L.sqLinked _ _ _ _ _ _ qq2513 qq2268 qq381 qq2514 (Cash.Proof.left1 _ _ _ _ _ qq2515 qq2516)
   have qq2518 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq2280 rfl
   have qq2519 := @Cash.Proof.epsR ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq25) 1 Cash.Proof.eps)
   have qq2520 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) qq2519 (@Eq.refl Bool true)
   have qq2521 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq25) 1 Cash.Proof.eps))
   have qq2522 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq2517)) (Cash.Proof.mulL _ _ _ _ _ _ qq2518 qq2520 qq2521)
   have qq2523 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) qq872 rfl
   have qq2524 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16, 0⟩) (⟨8, 0, 0⟩) qq1108 rfl
   have qq2525 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 16, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps))
   have qq2526 := Cash.Proof.heqMul _ _ _ qq1681 (Cash.Proof.mulL _ _ _ _ _ _ qq2523 qq2524 qq2525)
   have qq2527 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps))
   have qq2528 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq25) 1 Cash.Proof.eps))
   have qq2529 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 16, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq25) 1 Cash.Proof.eps)))
   have qq2530 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq2527 qq2528) qq2529
   have qq2531 := @Cash.Proof.ajs ℝ qq10 qq15 (Cash.Proof.leaf ⟨0, 16, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps))
   have qq2532 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨6114, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq146)) (Cash.Proof.node
     (Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps)))
   have qq2533 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1183016202, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨6114, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq146)) (Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps))))
   have qq2534 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq2467) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq25) 1 Cash.Proof.eps))
   have qq2535 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1183016202, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
     ⟨6114, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq146)) (Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq2467) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq25) 1 Cash.Proof.eps)))
   have qq2536 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq2532 qq2533) qq2534 qq2535
   have qq2537 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 16, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps)) qq15) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1183016202, 83332⟩ (Cash.Proof.pre
     (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨6114, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨0, 1, 0⟩ qq146)) (Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps))))) (Cash.Proof.node
     (Cash.Proof.leaf ⟨1, 0, 0⟩ qq2467) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq25) 1 Cash.Proof.eps))))
   have qq2538 := Cash.Proof.both _ _ _ _ _ _ _ qq2531 qq2536 qq2537
   have qq2539 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq2512 (Cash.Proof.hadd _ _ _ _ _ qq2526 qq2522 qq2530) qq2538
   have qq2540 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨117299477081179916, 0, 83332⟩) (⟨0, 1183016202, 83332⟩) (⟨117299475898163714, 0, 83332⟩) rfl
   have qq2541 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨117299475898163714, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq579)
   have qq2542 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨117299475898163714, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq579))
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨6114, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq146)) (Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps))))
   have qq2543 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq2540 qq2541) qq2542
   have qq2544 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨117299475898163714, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨1, 0, 0⟩ qq579)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨6114, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq146)) (Cash.Proof.node
     (Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq2467) (Cash.Proof.leaf
     ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq25) 1 Cash.Proof.eps)))
   have qq2545 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1016322521928681123100461, 1041662499999⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 16, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps)) qq15)
   have qq2546 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1016322521928681123100461, 1041662499999⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 16, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps)) qq15))
     (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps))
   have qq2547 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1016322521928681123100461, 1041662499999⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 16, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq525) 1 Cash.Proof.eps)) qq15)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨117299475898163714, 0, 83332⟩
     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq579)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨6114, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq146)) (Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq23) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq2467) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq25) 1 Cash.Proof.eps))))
   have qq2548 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq2545 qq2546) (Cash.Proof.right0 _ _ _ _ _ qq2543 qq2544) qq2547
   have qq2549 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq2464 qq2539 qq2548
   let qq2551 := Cash.Proof.node (Cash.Proof.node qq431 qq2396) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq2467)
   have qq2552 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq424 (@Cash.L.linkGiven ℝ _ _ _ _ qq2396 (@Cash.Proof.invOther ℝ _ qq7 qq7 _ _ (@Cash.Proof.normAtom ℝ qq10 qq7) (@Cash.Proof.normAtom ℝ qq10 qq7) (@Cash.Proof.normAtom ℝ _ _))
     (@Cash.Proof.normAtom ℝ qq10 (Real.log qq7⁻¹))) qq2469 qq392 (@Cash.Proof.aj ℝ qq10 qq431 qq2396) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ qq431 qq2396 _ _ _ qq426 qq2393 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z))
     (@Cash.Proof.azl ℝ _ _))
   have qq2553 := @Cash.L.weaken ℝ _ qq2466 1 3 rfl (Cash.L.refute _ _ qq2491)
   have qq2555 := fun (qq2550 : Cash.L.D qq2551 3) => Cash.L.orClash _ _ _ _ qq2552 qq2553 (@Cash.L.negD ℝ _ qq2551 _ 3 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ qq431 qq2396 _ _ _ _ _ qq428 qq2388
     (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)) qq2472 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)) qq2550)
   have qq2556 := @Cash.L.unpackD ℝ qq10 qq2551 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq2555)
   have qq2557 := @Cash.Proof.aLeaf ℝ qq10 qq78 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq2558 := @Cash.Proof.cLeaf ℝ qq10 qq78 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq2559 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq25) 1 Cash.Proof.eps))
   have qq2560 := Cash.L.sqLinked _ _ _ _ _ _ qq28 qq2513 qq379 qq2557 (Cash.Proof.left0 _ _ _ _ _ qq2558 qq2559)
   have qq2561 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq25) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq2562 := Cash.Proof.both _ _ _ _ _ _ _ qq2558 qq2561 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2563 := Cash.L.negD _ _ 4 qq2562 (Cash.L.packD _ _ qq2560)
   have qq2564 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq78) rfl
   have qq2565 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq2519 rfl
   have qq2566 := @Cash.Proof.aj ℝ qq10 qq79 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq25) 1 Cash.Proof.eps))
   have qq2567 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq10 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq2564 qq2565 qq2566) qq2563
   have qq2568 := @Cash.L.unpackD ℝ qq10 (Cash.Proof.node qq79 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq25) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq qq2567
   have qq2569 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq78) rfl
   have qq2570 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) qq2519 rfl
   have qq2571 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨4, 0, 0⟩ qq78) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq25) 1 Cash.Proof.eps))
   have qq2572 := Cash.Proof.heqMul _ _ _ qq2568 (Cash.Proof.mulL _ _ _ _ _ _ qq2569 qq2570 qq2571)
   have qq2573 := Cash.Proof.hadd _ _ _ _ _ qq2556 qq2572 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ qq431 qq2396 _ _ _ (@Cash.Proof.ajs ℝ _ qq2396 _) (@Cash.Proof.aj ℝ _ qq431 _)) (@Cash.Proof.aj ℝ _ _ _)
     (@Cash.Proof.aj ℝ _ _ _))
   have qq2574 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1016322521928681123100461, 1041662499999⟩ Cash.Proof.eps) qq431
   have qq2575 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1016322521928681123100461, 1041662499999⟩ Cash.Proof.eps) qq431) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 16, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq525) 1 Cash.Proof.eps)) qq15)
   have qq2576 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1016322521928681123100461, 1041662499999⟩ Cash.Proof.eps) qq431) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 16, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq525) 1 Cash.Proof.eps)) qq15)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps))
   have qq2577 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq2574 qq2575) qq2576
   have qq2578 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1016322521928681123100461, 1041662499999⟩ Cash.Proof.eps) qq431) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 16, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq525) 1 Cash.Proof.eps)) qq15)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ qq78) qq2396)
   have qq2579 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq25) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq2580 := Cash.Proof.both _ _ _ _ _ _ _ qq2497 qq2579 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2581 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨117299475898163714, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨1, 0, 0⟩ qq579)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨6114, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq146)) (Cash.Proof.node
     (Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps)))))
   have qq2582 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1016322521928681123100461, 1041662499999⟩ Cash.Proof.eps) qq431) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 16, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps)) qq15)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ qq78) qq2396)) (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.leaf ⟨117299475898163714, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq579)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
     ⟨6114, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq146)) (Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps)))))
   have qq2583 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq2577 qq2578) (Cash.Proof.left1 _ _ _ _ _ qq2580 qq2581) qq2582
   have qq2584 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq2549 qq2573 qq2583
   have qq2585 := @Cash.Proof.aLeaf ℝ qq10 Cash.Proof.eps (⟨1016322521927639460600461, 0, 1041662499999⟩) (⟨0, 1016322521928681123100461, 1041662499999⟩) (⟨0, 1, 0⟩) rfl
   have qq2586 := Cash.Proof.both _ _ _ _ _ _ _ qq2585 qq426 qq2159
   have qq2587 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq525) 1 Cash.Proof.eps) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
   have qq2588 := Cash.Proof.both _ _ _ _ _ _ _ qq2587 qq2471 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2589 := Cash.Proof.both _ _ _ _ _ _ _ qq2586 qq2588 qq2159
   have qq2590 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq520) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq2591 := Cash.Proof.both _ _ _ _ _ _ _ qq2589 qq2590 qq2159
   have qq2592 := @Cash.Proof.cLeaf ℝ qq10 qq78 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have qq2593 := Cash.Proof.both _ _ _ _ _ _ _ qq2592 qq2393 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2594 := Cash.Proof.both _ _ _ _ _ _ _ qq2591 qq2593 qq2159
   have qq2595 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 117299475898163714, 83332⟩) (⟨117299475898163714, 0, 83332⟩) rfl
   have qq2596 := Cash.Proof.both _ _ _ _ _ _ _ qq2595 qq581 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2597 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 6114, 0⟩) (⟨6114, 0, 0⟩) rfl
   have qq2598 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq146)
   have qq2599 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
   have qq2600 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq2601 := Cash.Proof.both _ _ _ _ _ _ _ qq2599 qq2600 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2602 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq146)
   have qq2603 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq2597 qq2598) qq2601 qq2602
   have qq2604 := Cash.Proof.both _ _ _ _ _ _ _ qq2596 qq2603 qq2598
   have qq2605 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq146) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq149)
   have qq2606 := Cash.Proof.both _ _ _ _ _ _ _ qq2594 (Cash.Proof.left0 _ _ _ _ _ qq2604 qq2605) (@Cash.Proof.aj ℝ _ _ _)
   have qq2610 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ qq15 _ _ _ qq68 qq2471 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)) (@Cash.Proof.azl ℝ qq10 qq133)
   have qq2611 := Cash.Proof.both _ _ _ _ _ _ _ qq68 qq2471 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2612 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre qq11 10 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq2613 := Cash.Proof.both _ _ _ _ _ _ _ qq68 qq2612 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2614 := @Cash.L.topD ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq11 10 Cash.Proof.eps)))
   have qq2618 := @Cash.Proof.aLeaf ℝ qq10 Cash.Proof.eps (⟨983073649315275456919, 0, 208332499999⟩) (⟨1, 0, 0⟩) (⟨983073649523607956919, 0, 208332499999⟩) rfl
   have qq2619 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨983073649523607956919, 0, 208332499999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq14)
   have qq2620 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨983073649523607956919, 0, 208332499999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq14)) (Cash.Proof.leaf ⟨0, 567310183752040, 83332⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have qq2621 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq2618 qq2619) qq2620
   have qq2624 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq78) rfl
   have qq2625 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨5, 0, 0⟩) (⟨0, 30, 0⟩) qq98 rfl
   have qq2626 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨5, 0, 0⟩) (⟨0, 30, 0⟩) qq1316 rfl
   have qq2627 := Cash.Proof.mulL _ _ _ _ _ _ qq2625 qq2626 (@Cash.Proof.aj ℝ _ _ _)
   have qq2628 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨5, 0, 0⟩ qq78) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 30, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 30, 0⟩
     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have qq2629 := Cash.Proof.hmul _ _ _ _ _ qq1313 (@Cash.Proof.hpos ℝ qq10 (⟨5, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq2624 qq2627 qq2628)
   have qq2630 := @Cash.Proof.aLeaf ℝ qq10 qq78 (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) (⟨4, 0, 0⟩) rfl
   have qq2631 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨983073649523607956919, 0, 208332499999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq14)) qq133) (Cash.Proof.leaf ⟨4, 0, 0⟩ qq78)
   have qq2632 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 567310183752040, 83332⟩) (⟨0, 30, 0⟩) (⟨0, 567310186252030, 83332⟩) rfl
   have qq2633 := @Cash.Proof.ajs ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 30, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have qq2634 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 567310186252030, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 30, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps)))
   have qq2635 := Cash.Proof.both _ _ _ _ _ _ _ qq2632 qq2633 qq2634
   have qq2636 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨983073649523607956919, 0, 208332499999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq14)) qq133) (Cash.Proof.leaf ⟨4, 0, 0⟩ qq78))
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 567310186252030, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 30, 0⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps))))
   have qq2637 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq2630 qq2631) qq2635 qq2636
   have qq2639 := @Cash.Proof.hpos ℝ qq10 (⟨5804790, 0, 83332⟩) rfl
   have qq2640 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5804790, 0, 83332⟩) (⟨0, 5804790, 83332⟩) qq98 rfl
   have qq2641 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 193492⟩) (⟨5804790, 0, 83332⟩) (⟨30, 0, 0⟩) qq1316 rfl
   have qq2642 := Cash.Proof.mulL _ _ _ _ _ _ qq2640 qq2641 (@Cash.Proof.aj ℝ _ _ _)
   have qq2643 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨30, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps))
   have qq2644 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 5804790, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨30, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps)))
   have qq2645 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 5804790, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨30, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq25) 1 Cash.Proof.eps))
   have qq2646 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq2643 qq2644) qq2645
   have qq2647 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq1638 qq2639 qq2642) (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq2517)) qq2646
   have qq2648 := @Cash.Proof.aLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨567310192056820, 0, 83332⟩) (⟨0, 5804790, 83332⟩) (⟨567310186252030, 0, 83332⟩) rfl
   have qq2649 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨567310186252030, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨30, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps)))
   have qq2650 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨567310186252030, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨30, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq25) 1 Cash.Proof.eps))
   have qq2651 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq2648 qq2649) qq2650
   have qq2652 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 983073649523607956919, 208332499999⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨567310186252030, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨30, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq23) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq25) 1 Cash.Proof.eps)))
   have qq2653 := @Cash.Proof.hpos ℝ qq10 (⟨983073649523607956919, 0, 208332499999⟩) rfl
   have qq2654 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨983073649523607956919, 0, 208332499999⟩) (⟨0, 983073649523607956919, 208332499999⟩) (@Cash.Proof.epsL ℝ qq10 Cash.Proof.eps) rfl
   have qq2655 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨983073649523607956919, 0, 208332499999⟩) (⟨567310192056820, 0, 83332⟩) qq98 rfl
   have qq2656 := Cash.Proof.mulL _ _ _ _ _ _ qq2654 qq2655 (@Cash.Proof.aj ℝ _ _ _)
   have qq2657 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq1552 qq2653 qq2656) qq2647 (Cash.Proof.left1 _ _ _ _ _ qq2651 qq2652)
   have qq2658 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ qq10 qq78) rfl
   have qq2659 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) qq2519 rfl
   have qq2660 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 4, 0⟩ qq78) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq25) 1 Cash.Proof.eps))
   have qq2661 := Cash.Proof.heqMul _ _ _ qq2568 (Cash.Proof.mulL _ _ _ _ _ _ qq2658 qq2659 qq2660)
   have qq2662 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 983073649523607956919, 208332499999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 4, 0⟩ qq78)
   have qq2663 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨567310186252030, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨30, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps))))
   have qq2664 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 983073649523607956919, 208332499999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 4, 0⟩ qq78)) (Cash.Proof.node (Cash.Proof.leaf ⟨567310186252030, 0, 83332⟩
     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨30, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps))))
   have qq2665 := Cash.Proof.both _ _ _ _ _ _ _ qq2662 (Cash.Proof.left1 _ _ _ _ _ qq2515 qq2663) qq2664
   have qq2666 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq2657 qq2661 qq2665
   have qq2667 := @Cash.Proof.cLeaf ℝ qq10 qq78 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have qq2668 := @Cash.Proof.cLeaf ℝ qq10 Cash.Proof.eps (⟨983073649523607956919, 0, 208332499999⟩) (⟨0, 983073649523607956919, 208332499999⟩) rfl
   have qq2669 := @Cash.Proof.azl ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq14)
   have qq2670 := @Cash.Proof.aj ℝ qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq14) qq133
   have qq2671 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq2668 qq2669) qq2670
   have qq2672 := @Cash.Proof.azr ℝ qq10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq14) qq133)
   have qq2673 := Cash.Proof.both _ _ _ _ _ _ _ qq2671 qq2667 qq2672
   have qq2674 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 567310186252030, 83332⟩) (⟨567310186252030, 0, 83332⟩) rfl
   have qq2675 := @Cash.Proof.cLeaf ℝ qq10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 30, 0⟩) (⟨30, 0, 0⟩) rfl
   have qq2676 := Cash.Proof.both _ _ _ _ _ _ _ qq2675 qq2271 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2677 := Cash.Proof.both _ _ _ _ _ _ _ qq2674 qq2676 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)
   have qq2678 := Cash.Proof.both _ _ _ _ _ _ _ qq2673 qq2677 qq2672
   have qq2681 := fun (qq1 : ¬(Nat.cast (qq4 ^ 5) + 1) * (qq6 / qq7) + qq8 ≤ qq6) => have qq423 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq411 qq422 qq419) (@Cash.Proof.negLE ℝ _ _ qq6 qq1) :);
     have qq434 := (fun (qq263 : Cash.L.D qq148 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq152 qq424 qq274 (Cash.Proof.left0 _ _ _ _ _ qq426 qq427) _ _ 1 7 qq263 (Cash.L.refute _ _ qq376) (Cash.L.packD _ _ qq423)
     (Cash.L.negD _ _ _ qq430 qq432) (@Eq.refl Bool true) :); have qq787 := (fun (qq435 : Cash.L.D (Cash.Proof.node qq431 qq150) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq152 qq424 qq274 (Cash.Proof.left0 _ _ _ _ _ qq426 qq427) _ _ 1 6
     (@Cash.L.topD ℝ qq10 qq148) (Cash.L.refute _ _ qq785) (Cash.L.packD _ _ qq423) (@Cash.L.negD ℝ _ _ _ 5 qq430 qq435) rfl :); have qq788 := (Cash.L.negD _ _ _ qq430 (Cash.L.refute _ _ qq787) :); have qq789 := (@Cash.L.unpackD ℝ qq10
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq425) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq149)) Cash.Proof.Kind.gt qq788 :); have qq802 := (Cash.Proof.hadd _ _ _ _ _ qq789 qq801 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
     (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :); have qq810 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq102 qq803 qq806) qq802
     (Cash.Proof.both _ _ _ _ _ _ _ qq807 qq808 qq809) :); have qq823 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq810 qq822 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have qq866 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq823 qq857 qq865 :); have qq878 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq866 qq877
     (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
     have qq1183 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq878 qq1149 qq1182 :); have qq1478 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq1183 qq1428 qq1477 :);
     have qq2213 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq1478 qq2158 qq2212 :); have qq2216 := (Cash.L.negD _ _ 1 qq2215 (Cash.L.packD _ Cash.Proof.Kind.gt qq2213) :); have qq2237 := (fun
     (qq134 : Cash.L.D qq151 6) => Cash.L.Triangle.conflict _ _ _ _ _ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ qq144 qq147 _ qq148 (@Cash.Proof.right1 ℝ _ qq139 qq140 qq147 _ _ (@Cash.Proof.ajs ℝ _ qq147 qq140) (@Cash.Proof.aj ℝ _ qq139 _))
     (@Cash.Proof.aj ℝ _ _ qq144)) qq152 qq153 qq154 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ qq110 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.both ℝ _ _ qq150 _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ qq68 (@Cash.Proof.azl ℝ _ _))
     (@Cash.Proof.cLeaf ℝ _ qq149 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ qq68 (@Cash.Proof.left1 ℝ _ _ qq150 _ _ _ (@Cash.Proof.cLeaf ℝ _ qq149 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) qq162 (Cash.Proof.mulL _ _ _ _ _ _ qq214 qq242 qq262) _ _ _ 2 _ 7 (Cash.L.refute _ _ qq434) (@Cash.L.topD ℝ qq10 qq147) (@Cash.L.topD ℝ qq10 qq145) qq2216 qq134
     (Cash.L.negD _ _ _ qq2235 (@Cash.L.topD ℝ _ _)) rfl :); have qq2238 := (@Cash.L.unpackD ℝ qq10 qq151 Cash.Proof.Kind.gt (Cash.L.refute _ _ qq2237) :); have qq2247 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _
     (Cash.Proof.hmul _ _ _ _ _ qq102 qq2239 qq2242) qq789 qq2246 :); have qq2609 := (fun (qq132 : Cash.L.D (Cash.Proof.node qq108 qq133) 1) => have qq2252 := (@Cash.L.unpackD ℝ qq10
     (Cash.Proof.node qq108 qq133) Cash.Proof.Kind.gt qq132 :); have qq2265 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq2247 (Cash.Proof.hadd _ _ _ _ _ qq2251 qq2252 qq2257) qq2264 :);
     have qq2359 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq2265 qq2344 qq2358 :); have qq2451 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq2359 qq2431 qq2450 :);
     have qq2607 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq2451 qq2584 qq2606 :); have qq2608 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq2238 qq2607 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ qq68
     (@Cash.Proof.both ℝ _ _ qq150 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq146 _ _ (@Eq.refl Bool true)) qq429 (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)) (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)) :); (Cash.Proof.hfalse qq2608 :) :); have qq2616 := (fun
     (qq107 : Cash.L.D qq108 6) => Cash.L.Triangle.conflict _ _ _ _ _ _ _ _ _ _ _ qq109 qq18 qq19 (@Cash.L.linkOne ℝ qq10 Cash.L.Rules.realLaw) qq111 qq2610 qq2611 qq112 qq125 _ _ _ _ _ 7 (Cash.L.refute _ _ qq130)
     (@Cash.L.topD ℝ qq10 qq12) qq131 (Cash.L.refute _ _ qq2609) qq107 (Cash.L.negD _ _ _ qq2613 qq2614) (@Eq.refl Bool true) :); have qq2617 := (@Cash.L.unpackD ℝ qq10 qq108 Cash.Proof.Kind.gt (Cash.L.refute _ _ qq2616) :);
     have qq2622 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq102 qq103 qq106) qq2617 qq2621 :); have qq2623 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq2622 qq2276 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@Cash.Proof.right0 ℝ _ qq133 qq934 _ _ _ (@Cash.Proof.aj ℝ _ _ qq133) (@Cash.Proof.aj ℝ _ _ qq934)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :);
     have qq2638 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq2623 qq2629 qq2637 :); have qq2679 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq2638 qq2666 qq2678 :);
     have qq2680 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq92 qq2679 (@Cash.Proof.both ℝ _ qq15 _ _ qq133 _ _ _ qq2495 (@Cash.Proof.cLeaf ℝ _ qq16 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq10 Cash.Proof.z)) :);
     (Cash.Proof.hfalse qq2680 :)
   exact Classical.byContradiction qq2681)
