-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Gate.Cash.Play
public import OAI.NumberTheory.EllipticRank.Gate.Contract
public import OAI.NumberTheory.EllipticRank.Gate.Stock

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits Spectrum Gems _root_.OAI.NumberTheory.EllipticRank.Inv

namespace Script
variable {t : Script} {r s : Shard}

namespace Play
variable (q : Play t r)
open Mark Key

/-- Primitive supply. Gate gets full input register, presented
diagonally (expedition will issue graph instead). -/
abbrev supplier : Supplier t.toTheater r (t.cat r)
  | .mark (.gate _) => t.twin r
  | .mark (.mask u) => q.m.supply u
  | .win j => q.win j
  | .nil _ => Pile.nil ..

/-- Cast with award as posted score on demands. -/
abbrev cast : Cast t r where
  packet
    | .key k => (q.supplier k).packet
    | .aux a => (t.side r).packet a
  score j := (q.m.bill j).receipt.award

lemma match_bill (j) : q.supplier.bill (q.cast.award j) = q.m.bill j := rfl

lemma honors {d} (h : q.cast.Accept d) : q.supplier.honors d := by
  cases h with
  | award j =>
    constructor
    · exact q.m.scope j
    · exact le_rfl
  | pad a ha =>
    refine ⟨⟨ha,?_,fun _ => ha, nofun, nofun⟩,
      q.supplier.pad_award _ _⟩
    change (Fintype.card Empty : ℝ) ≤ _
    simp

lemma win_near (j) : (q.supplier.invoice (q.cast.award j)).Near (q.win j) := q.near j

variable (C : t.Rolling)
include C

lemma mask_loss (u) : (q.m.set u).loss ≤ (t.N:ℝ)⁻¹ :=
  (q.m.set u).bound (q.m.best u) C (q.m.home u)

lemma mask_cost (u) : (q.m.set u).x.ht ≤ (t.item u).h + (t.N:ℝ)⁻¹ :=
  sub_le_iff_le_add'.mp ((q.m.set u).pays.2.2.1.trans (q.mask_loss C u))

lemma quality : q.cast.Quality where
  tone k := (q.supplier k).tone
  side _ := rfl
  fresh_rate := q.m.rate
  fresh_cost := q.m.cost
  gate_rate _ := t.twin_e r
  gate_cost _ := (t.twin_cost r)
  mask u := (q.m.set u).tuned
  mask_rate u :=
    sub_le_iff_le_add'.mp ((q.m.set u).pays.2.2.2.trans (q.mask_loss C u))
  mask_cost := q.mask_cost C

lemma supply_rate (k) : (q.supplier k).e ≤ (t.I.M:ℝ)^4 := by
  apply (C.cap _).trans
  apply le_trans (b := (t.I.M:ℝ)) _ (by (set_option backward.isDefEq.respectTransparency false in
                                         let qq2 : ℝ := Nat.cast t.I.M
                                         let qq4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                         let qq5 := Cash.Proof.pre qq2 1 Cash.Proof.eps
                                         let qq6 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq5
                                         let qq7 := Cash.Proof.pre (Cash.L.Lg qq6) 1 Cash.Proof.eps
                                         let qq8 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq7
                                         have qq9 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have qq10 := Cash.Proof.left0 _ _ _ _ _ qq9 (@Cash.Proof.azl ℝ qq4 qq6)
                                         have qq11 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 0⟩) rfl)
                                         have qq14 := @Cash.Proof.cLeaf ℝ qq4 qq5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have qq15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) qq14
                                         have qq16 := @Cash.Proof.azl ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq5)
                                         have qq17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq4) qq15 qq16
                                         have qq20 := Cash.Proof.preB qq2 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps)
                                         have qq21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq20 rfl
                                         have qq22 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.powDouble ℝ _ qq2 1 qq6 _ (@Cash.Proof.normPowOne ℝ _ qq2 qq6 (@Cash.Proof.normAtom ℝ qq4 qq2)) (@Cash.Proof.mLeaf ℝ _ qq5 qq5 _ _ _ _
                                           (@Cash.Proof.preB ℝ _ qq2 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps)) rfl)) qq21
                                         have qq23 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre qq2 4 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have qq24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) (Cash.Proof.normNeg _ _ _ qq22 qq23) (@Cash.Proof.ajs ℝ _ qq6 _)
                                         have qq26 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre qq2 4 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have qq27 := Cash.Proof.both _ _ _ _ _ _ _ qq26 qq14 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                         let qq28 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 4 Cash.Proof.eps)
                                         have qq29 := @Cash.Proof.cLeaf ℝ qq4 qq5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have qq30 := Cash.Proof.left1 _ _ _ _ _ qq29 (@Cash.Proof.azr ℝ qq4 qq28)
                                         have qq31 := @Cash.Proof.cLeaf ℝ qq4 qq7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         let qq32 := Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps
                                         have qq33 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq32)
                                         have qq34 := @Cash.L.topD ℝ qq4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq32) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq7))
                                         have qq41 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have qq42 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq4) qq41
                                         have qq43 := @Cash.Proof.ajs ℝ qq4 qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                         have qq44 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) qq42 qq43
                                         have qq49 := Cash.Proof.both _ _ _ _ _ _ _ qq41 qq29 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                         have qq56 := Cash.Proof.preB qq2 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps)
                                         have qq57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq56 rfl
                                         have qq64 := @Cash.Proof.cLeaf ℝ qq4 qq32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have qq65 := Cash.Proof.both _ _ _ _ _ _ _ qq64 qq31 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                         have qq67 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) (@Cash.Proof.epsR ℝ qq4 qq32) rfl
                                         have qq68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ qq4 qq7) rfl
                                         have qq69 := Cash.Proof.mulL _ _ _ _ _ _ qq67 qq68 (@Cash.Proof.aj ℝ _ _ _)
                                         have qq71 := @Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 2 Cash.Proof.eps))
                                         have qq72 := @Cash.Proof.aLeaf ℝ qq4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 2 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have qq73 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 2 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have qq74 := Cash.L.sqLinked _ _ _ _ _ _ qq71 (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq28) qq21 qq72 (Cash.Proof.left1 _ _ _ _ _ qq73 qq33)
                                         have qq75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ qq4 qq32) rfl
                                         have qq76 := @Cash.Proof.epsR ℝ qq4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 2 Cash.Proof.eps))) 1 Cash.Proof.eps)
                                         have qq77 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 2⟩) (⟨0, 2, 2⟩) qq76 (@Eq.refl Bool true)
                                         have qq78 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 2⟩ qq32) (Cash.Proof.leaf ⟨0, 2, 2⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
                                           (Cash.Proof.pre qq2 2 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                         have qq79 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq74)) (Cash.Proof.mulL _ _ _ _ _ _ qq75 qq77 qq78)
                                         have qq81 := @Cash.Proof.aLeaf ℝ qq4 qq7 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have qq82 := @Cash.Proof.cLeaf ℝ qq4 qq7 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have qq83 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 2 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                         have qq84 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq6) qq71 qq57 qq81 (Cash.Proof.left1 _ _ _ _ _ qq82 qq83)
                                         have qq85 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 2⟩) (⟨0, 4, 2⟩) (@Cash.Proof.epsR ℝ qq4 qq7) rfl
                                         have qq86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 2⟩) (⟨2, 0, 2⟩) qq76 rfl
                                         have qq87 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨2, 0, 2⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 2 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                           ⟨0, 4, 2⟩ qq7)
                                         have qq88 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq84)) (Cash.Proof.mulL _ _ _ _ _ _ qq86 qq85 qq87)
                                         have qq89 := @Cash.Proof.aLeaf ℝ qq4 qq7 (⟨1, 0, 2⟩) (⟨0, 4, 2⟩) (⟨0, 1, 0⟩) rfl
                                         have qq90 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 2 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 2, 2⟩) (⟨2, 0, 2⟩) rfl
                                         have qq91 := @Cash.Proof.azl ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq7)
                                         have qq93 := @Cash.Proof.cLeaf ℝ qq4 qq7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have qq95 := fun (qq1 : (¬qq2 ≤ qq2 ^ 4 :)) => have qq25 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq24 (@Cash.Proof.negLE ℝ _ qq2 _ qq1) :); have qq36 := (fun (qq19 : Cash.L.D qq6 6) =>
                                           Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq28) (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq6) qq30 (Cash.Proof.left1 _ _ _ _ _ qq31 qq33) 5 _ 2 _
                                           (Cash.L.packD _ _ (Cash.Proof.hsq _ _ qq21)) qq19 (Cash.L.negD _ _ 1 qq27 (Cash.L.packD _ _ qq25)) qq34 (@Eq.refl Bool true) :); have qq37 := (@Cash.L.weaken ℝ _ qq6 1 3 rfl
                                           (Cash.L.refute _ _ qq36) :); have qq39 := (fun (qq13 : qq2 = 0) => have qq18 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq17 qq13 :); have qq38 := (Cash.L.intersect _ 4 3
                                           (Cash.L.packD _ _ qq18) (Cash.L.negD _ _ _ qq14 qq37) :); (Cash.L.botD _ qq38 :) :); have qq48 := (fun (qq12 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                           ⟨0, 1, 0⟩ qq5)) 1) => have qq47 := (fun (qq40 : 1 ≤ qq2) => have qq45 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq44 qq40 :); have qq46 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ qq45)
                                           (@Cash.L.negD ℝ _ _ _ 1 (@Cash.Proof.both ℝ _ _ _ _ qq6 _ _ _ qq41 qq29 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) qq12) :); (Cash.L.botD _ qq46 :) :); (Or.elim (@Cash.L.Rules.natGap _) qq39 qq47 :) :);
                                           have qq51 := (fun (qq3 : Cash.L.D qq8 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq6) (@Cash.L.linkOne ℝ qq4 Cash.L.Rules.realLaw) qq10
                                           (@Cash.Proof.azr ℝ qq4 qq8) _ 1 5 _ (@Cash.L.topD ℝ qq4 qq6) qq11 (Cash.L.negD _ _ _ qq49 (Cash.L.refute _ _ qq48)) qq3 rfl :); have qq52 := (@Cash.L.unpackD ℝ qq4 qq8 Cash.Proof.Kind.ge
                                           (Cash.L.refute _ _ qq51) :); have qq59 := (fun (qq55 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 2 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ qq57 _ _ _
                                           (Cash.L.refute _ _ qq36) (Cash.L.refute _ _ qq36) qq55 (@Eq.refl Bool true) :); have qq61 := (fun (qq54 : Cash.L.D qq28 6) => Cash.L.Product.conflict _ _ _ qq21 _ _ _ (Cash.L.refute _ _ qq59)
                                           (Cash.L.refute _ _ qq59) qq54 rfl :); have qq63 := (fun (qq53 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq32) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq7)) 5) =>
                                           Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq28) (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq6) qq30 (Cash.Proof.left1 _ _ _ _ _ qq31 qq33) _ _ 2 _
                                           (Cash.L.refute _ _ qq61) (@Cash.L.topD ℝ qq4 qq6) (Cash.L.negD _ _ 1 qq27 (Cash.L.packD _ _ qq25)) qq53 rfl :); have qq66 := (@Cash.L.unpackD ℝ qq4 (Cash.Proof.node (Cash.Proof.leaf
                                           ⟨0, 1, 0⟩ qq32) qq8) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ qq65 (Cash.L.refute _ _ qq63)) :); have qq70 := (Cash.Proof.hmul _ _ _ _ _ qq66 (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 2⟩) rfl) qq69 :);
                                           have qq80 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq70 qq79 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq32 _ _ (@Eq.refl Bool true))
                                           (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have qq92 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq80 qq88 (Cash.Proof.both _ _ _ _ _ _ _ qq90 qq89 qq91) :);
                                           have qq94 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq52 qq92 qq93 :); (Cash.Proof.hfalse qq94 :)
                                         exact Classical.byContradiction qq95))
  cases k with
  | mark m =>
    exact (t.vol_pair r).trans (by (set_option backward.isDefEq.respectTransparency false in
                                    let qq2 := t.I
                                    let qq3 : ℝ := Nat.cast qq2.G
                                    let qq4 : ℝ := Nat.cast qq2.M
                                    let qq6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                    let qq7 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 3 Cash.Proof.eps)
                                    let qq8 := Cash.Proof.pre (Cash.L.Lg qq7) 1 Cash.Proof.eps
                                    let qq9 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq8
                                    let qq10 := Cash.Proof.pre qq4 1 Cash.Proof.eps
                                    let qq11 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq10
                                    let qq12 := Cash.Proof.pre (Cash.L.Lg qq11) 1 Cash.Proof.eps
                                    let qq13 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq12
                                    let qq14 := Cash.Proof.node qq9 qq13
                                    let qq17 := Cash.Proof.pre qq3 64 Cash.Proof.eps
                                    let qq18 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq17
                                    let qq20 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 32 Cash.Proof.eps)
                                    let qq22 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 16 Cash.Proof.eps)
                                    let qq24 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 8 Cash.Proof.eps)
                                    let qq26 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps)
                                    let qq28 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 2 Cash.Proof.eps)
                                    have qq29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ qq3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                      (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ _ _)
                                    have qq31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq6) (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                    have qq32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq4) qq31 (@Cash.Proof.azr ℝ qq6 qq11)
                                    have qq33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq32 (@Cash.Rules.natNonneg ℝ _ _)
                                    have qq34 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq6 qq3)
                                    have qq35 := Cash.Proof.preB qq3 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                    have qq36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq35 rfl
                                    have qq37 := Cash.Proof.preB qq3 _ _ _ 2 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                    have qq38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq37 rfl
                                    have qq39 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq34 qq36) (@Cash.Proof.normAtom ℝ qq6 qq3) qq38
                                    have qq40 := @Cash.Proof.cLeaf ℝ qq6 qq10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have qq41 := @Cash.Proof.normNeg ℝ _ qq4 qq11 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq10) (@Cash.Proof.normAtom ℝ qq6 qq4) qq40
                                    have qq42 := @Cash.Proof.aj ℝ qq6 qq7 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq10)
                                    have qq58 := Cash.Proof.preB qq3 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                    have qq59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq58 rfl
                                    have qq60 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq34 qq36) qq59
                                    have qq61 := Cash.Proof.preB qq3 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                    have qq62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq61 rfl
                                    have qq63 := Cash.Proof.preB qq3 _ _ _ 8 8 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                    have qq64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq63 rfl
                                    have qq65 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq60 qq62) qq64
                                    have qq66 := Cash.Proof.preB qq3 _ _ _ 16 16 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                    have qq67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq66 rfl
                                    have qq68 := Cash.Proof.preB qq3 _ _ _ 32 32 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                    have qq69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq68 rfl
                                    have qq70 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq65 qq67) qq69
                                    have qq71 := @Cash.Proof.cLeaf ℝ qq6 qq17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have qq72 := @Cash.Proof.normNeg ℝ _ (qq3 ^ 64 :) qq18 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq17) qq70 qq71
                                    have qq73 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq4) qq72 (@Cash.Proof.ajs ℝ _ qq11 _)
                                    have qq74 := And.left (And.right (And.right (Dial.pay t.toDial)))
                                    have qq75 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq73 qq74
                                    have qq76 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ qq11 qq18 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq17 _ _ rfl) qq40 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)) (Cash.L.packD _ _ qq75)
                                    have qq82 := @Cash.Proof.hpos ℝ qq6 (⟨100000000, 0, 69314718⟩) rfl
                                    have qq83 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                    have qq84 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have qq85 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                    have qq86 := Cash.L.log2Upper _ _ qq83 (Cash.Proof.left1 _ _ _ _ _ qq84 qq85)
                                    have qq87 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                    have qq88 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                    have qq89 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) qq88 rfl
                                    have qq90 := Cash.Proof.mulL _ _ _ _ _ _ qq87 qq89 (@Cash.Proof.aj ℝ _ _ _)
                                    have qq91 := Cash.L.posScaleD _ _ _ 1 qq82 qq90 (Cash.L.packD _ _ qq86)
                                    have qq92 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq91
                                    have qq93 := @Cash.Proof.hpos ℝ qq6 (⟨26077786394770181648379, 0, 13950781249⟩) rfl
                                    have qq94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨26077786394770181648379, 0, 13950781249⟩) (⟨26077786394770181648379, 0, 13950781249⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                    have qq95 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨26077786394770181648379, 0, 13950781249⟩) (⟨0, 48156534523794048, 17856⟩) qq88 rfl
                                    have qq96 := Cash.Proof.mulL _ _ _ _ _ _ qq94 qq95 (@Cash.Proof.aj ℝ _ _ _)
                                    let qq97 := Cash.Proof.pre qq3 1 Cash.Proof.eps
                                    let qq98 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq97
                                    let qq99 := Cash.Proof.pre (Cash.L.Lg qq98) 1 Cash.Proof.eps
                                    have qq100 := @Cash.Proof.aLeaf ℝ qq6 qq99 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have qq101 := @Cash.Proof.cLeaf ℝ qq6 qq99 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let qq102 := Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps
                                    let qq103 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq102
                                    have qq104 := Cash.Proof.left1 _ _ _ _ _ qq101 (@Cash.Proof.azr ℝ qq6 qq103)
                                    have qq105 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq98) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq28) qq36 qq100 qq104
                                    have qq106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨31, 0, 0⟩) (⟨31, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq102) (@Eq.refl Bool true)
                                    have qq107 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨31, 0, 0⟩) (⟨0, 62, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq99) rfl
                                    have qq108 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨31, 0, 0⟩ qq102) (Cash.Proof.leaf ⟨0, 62, 0⟩ qq99)
                                    have qq109 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq105)) (Cash.Proof.mulL _ _ _ _ _ _ qq106 qq107 qq108)
                                    let qq110 := Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps
                                    have qq111 := @Cash.Proof.aLeaf ℝ qq6 qq110 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have qq112 := @Cash.Proof.cLeaf ℝ qq6 qq110 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let qq113 := Cash.Proof.pre (Cash.L.Lg qq18) 1 Cash.Proof.eps
                                    let qq114 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq113
                                    have qq115 := Cash.Proof.left1 _ _ _ _ _ qq112 (@Cash.Proof.azr ℝ qq6 qq114)
                                    have qq116 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq20) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq18) qq69 qq111 qq115
                                    have qq117 := Cash.Proof.hadd _ _ _ _ _ qq109 (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq116)) (@Cash.Proof.both ℝ _ _ _ qq114 _ _ _ _ (@Cash.Proof.aj ℝ _ _ qq114) (@Cash.Proof.ajs ℝ _ _ _)
                                      (@Cash.Proof.aj ℝ _ _ _))
                                    let qq118 := qq2.L
                                    let qq119 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq118 8 Cash.Proof.eps)
                                    have qq120 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq119
                                    let qq121 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq118 16 Cash.Proof.eps)
                                    have qq122 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq121
                                    have qq123 := Cash.Proof.preB qq118 _ _ _ 8 8 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                    have qq124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq123 rfl
                                    let qq125 := Cash.Proof.pre (Cash.L.Lg qq119) 1 Cash.Proof.eps
                                    have qq126 := @Cash.Proof.aLeaf ℝ qq6 qq125 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have qq127 := @Cash.Proof.cLeaf ℝ qq6 qq125 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let qq128 := Cash.Proof.pre (Cash.L.Lg qq121) 1 Cash.Proof.eps
                                    let qq129 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq128
                                    have qq130 := Cash.Proof.left1 _ _ _ _ _ qq127 (@Cash.Proof.azr ℝ qq6 qq129)
                                    have qq131 := Cash.L.sqLinked _ _ _ _ _ _ qq120 qq122 qq124 qq126 qq130
                                    have qq132 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨122, 0, 0⟩) (⟨122, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq128) (@Eq.refl Bool true)
                                    have qq133 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨122, 0, 0⟩) (⟨0, 244, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq125) (@Eq.refl Bool true)
                                    have qq134 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨122, 0, 0⟩ qq128) (Cash.Proof.leaf ⟨0, 244, 0⟩ qq125)
                                    have qq135 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq131)) (Cash.Proof.mulL _ _ _ _ _ _ qq132 qq133 qq134)
                                    let qq136 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq118 4 Cash.Proof.eps)
                                    have qq137 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq136
                                    have qq138 := Cash.Proof.preB qq118 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                    have qq139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq138 rfl
                                    let qq140 := Cash.Proof.pre (Cash.L.Lg qq136) 1 Cash.Proof.eps
                                    have qq141 := @Cash.Proof.aLeaf ℝ qq6 qq140 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have qq142 := @Cash.Proof.cLeaf ℝ qq6 qq140 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have qq143 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq125)
                                    have qq144 := Cash.L.sqLinked _ _ _ _ _ _ qq137 qq120 qq139 qq141 (Cash.Proof.left1 _ _ _ _ _ qq142 qq143)
                                    have qq145 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨244, 0, 0⟩) (⟨244, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq125) rfl
                                    have qq146 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨244, 0, 0⟩) (⟨0, 488, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq140) (@Eq.refl Bool true)
                                    have qq147 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨244, 0, 0⟩ qq125) (Cash.Proof.leaf ⟨0, 488, 0⟩ qq140)
                                    have qq148 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq144)) (Cash.Proof.mulL _ _ _ _ _ _ qq145 qq146 qq147)
                                    have qq149 := Cash.Proof.hadd _ _ _ _ _ qq135 qq148 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq125 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _))
                                      (@Cash.Proof.aj ℝ _ _ _))
                                    have qq150 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq117 qq149 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                                      (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                    have qq151 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq92 qq93 qq96) qq150 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _
                                      (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                    let qq152 := Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps
                                    have qq153 := @Cash.Proof.aLeaf ℝ qq6 qq152 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have qq154 := @Cash.Proof.cLeaf ℝ qq6 qq152 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let qq155 := Cash.Proof.pre (Cash.L.Lg qq22) 1 Cash.Proof.eps
                                    let qq156 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq155
                                    have qq157 := Cash.Proof.left1 _ _ _ _ _ qq154 (@Cash.Proof.azr ℝ qq6 qq156)
                                    have qq158 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq24) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq22) qq64 qq153 qq157
                                    have qq159 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq155) (@Eq.refl Bool true)
                                    have qq160 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq152) (@Eq.refl Bool true)
                                    let qq161 := Cash.Proof.leaf ⟨0, 8, 0⟩ qq152
                                    have qq162 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨4, 0, 0⟩ qq155) qq161
                                    have qq163 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq158)) (Cash.Proof.mulL _ _ _ _ _ _ qq159 qq160 qq162)
                                    have qq164 := @Cash.Proof.aLeaf ℝ qq6 qq128 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let qq165 := Cash.Proof.pre qq118 32 Cash.Proof.eps
                                    let qq166 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq165
                                    have qq167 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq166
                                    have qq168 := Cash.Proof.preB qq118 _ _ _ 16 16 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                    have qq169 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq168 rfl
                                    have qq170 := @Cash.Proof.cLeaf ℝ qq6 qq128 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let qq171 := Cash.Proof.pre (Cash.L.Lg qq166) 1 Cash.Proof.eps
                                    let qq172 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq171
                                    have qq173 := Cash.Proof.left0 _ _ _ _ _ qq170 (@Cash.Proof.azl ℝ qq6 qq172)
                                    have qq174 := Cash.L.sqLinked _ _ _ _ _ _ qq122 qq167 qq169 qq164 qq173
                                    have qq175 := @Cash.Proof.cLeaf ℝ qq6 qq171 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have qq176 := Cash.Proof.both _ _ _ _ _ _ _ qq170 qq175 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                    have qq177 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq128) rfl
                                    have qq178 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq171) rfl
                                    let qq179 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq171
                                    have qq180 := Cash.Proof.mulL _ _ _ _ _ _ qq177 qq178 (@Cash.Proof.aj ℝ qq6 qq129 qq179)
                                    have qq181 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq180 (Cash.L.negD _ _ 4 qq176 (Cash.L.packD _ _ qq174))
                                    have qq182 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq129 qq179) Cash.Proof.Kind.eq qq181
                                    have qq183 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 122, 0⟩) (⟨0, 122, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq128) rfl
                                    have qq184 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 122, 0⟩) (⟨61, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq171) rfl
                                    let qq185 := Cash.Proof.leaf ⟨0, 122, 0⟩ qq128
                                    have qq186 := @Cash.Proof.aj ℝ qq6 qq185 (Cash.Proof.leaf ⟨61, 0, 0⟩ qq171)
                                    have qq187 := Cash.Proof.heqMul _ _ _ qq182 (Cash.Proof.mulL _ _ _ _ _ _ qq183 qq184 qq186)
                                    have qq188 := Cash.Proof.hadd _ _ _ _ _ qq163 qq187 (@Cash.Proof.left0 ℝ _ _ qq161 _ _ _ (@Cash.Proof.right1 ℝ _ qq185 _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ qq185 _))
                                      (@Cash.Proof.aj ℝ _ _ qq161))
                                    have qq189 := @Cash.Proof.aLeaf ℝ qq6 qq155 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have qq190 := @Cash.Proof.cLeaf ℝ qq6 qq155 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have qq191 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq110)
                                    have qq192 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq22) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq20) qq67 qq189 (Cash.Proof.left0 _ _ _ _ _ qq190 qq191)
                                    have qq193 := @Cash.Proof.cLeaf ℝ qq6 qq110 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have qq194 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq155) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq110) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq155) (Cash.Proof.leaf
                                      ⟨0, 1, 0⟩ qq110) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq190 qq193 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                    have qq195 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq155) rfl
                                    have qq196 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq110) (@Eq.refl Bool true)
                                    let qq197 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq110
                                    have qq198 := Cash.Proof.mulL _ _ _ _ _ _ qq195 qq196 (@Cash.Proof.aj ℝ qq6 qq156 qq197)
                                    have qq199 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq198 (Cash.L.negD _ _ 4 qq194 (Cash.L.packD _ _ qq192))
                                    have qq200 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq156 qq197) Cash.Proof.Kind.eq qq199
                                    have qq201 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq155) rfl
                                    have qq202 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq110) rfl
                                    let qq203 := Cash.Proof.leaf ⟨0, 4, 0⟩ qq155
                                    let qq204 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq110
                                    have qq205 := Cash.Proof.mulL _ _ _ _ _ _ qq201 qq202 (@Cash.Proof.aj ℝ qq6 qq203 qq204)
                                    let qq207 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq8
                                    let qq208 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq99
                                    let qq209 := Cash.Proof.node qq103 (Cash.Proof.node qq207 qq208)
                                    have qq210 := @Cash.Proof.cLeaf ℝ qq6 qq102 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have qq211 := @Cash.Proof.cLeaf ℝ qq6 qq99 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have qq212 := @Cash.Proof.left1 ℝ _ qq9 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq99) qq208 Cash.Proof.z qq9 qq211 (@Cash.Proof.azr ℝ qq6 qq9)
                                    have qq213 := Cash.Proof.both _ _ _ _ _ _ _ qq210 qq212 (@Cash.Proof.azl ℝ qq6 qq9)
                                    have qq214 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq28) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq98) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq7) qq38
                                      (@Cash.Proof.aj ℝ qq6 qq103 qq208) qq213
                                    have qq216 := @Cash.Proof.cLeaf ℝ qq6 qq102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have qq217 := @Cash.Proof.cLeaf ℝ qq6 qq8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have qq218 := @Cash.Proof.cLeaf ℝ qq6 qq99 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have qq219 := Cash.Proof.both _ _ _ _ _ _ _ qq217 qq218 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                    have qq220 := Cash.Proof.both _ _ _ _ _ _ _ qq216 qq219 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                    let qq224 := Cash.Proof.node qq204 qq207
                                    have qq225 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq204 qq207) (@Cash.Proof.aj ℝ qq6 qq224 qq208)
                                    let qq226 := Cash.Proof.node qq224 qq208
                                    have qq227 := Cash.Proof.left1 _ _ _ _ _ qq225 (@Cash.Proof.aj ℝ qq6 qq203 qq226)
                                    have qq228 := @Cash.Proof.aj ℝ qq6 qq103 (Cash.Proof.node qq203 qq226)
                                    let qq230 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq118 2 Cash.Proof.eps)
                                    have qq231 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq230
                                    have qq232 := Cash.Proof.preB qq118 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                    have qq233 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq232 rfl
                                    let qq234 := Cash.Proof.pre (Cash.L.Lg qq230) 1 Cash.Proof.eps
                                    have qq235 := @Cash.Proof.aLeaf ℝ qq6 qq234 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have qq236 := @Cash.Proof.cLeaf ℝ qq6 qq234 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have qq237 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq140)
                                    have qq238 := Cash.L.sqLinked _ _ _ _ _ _ qq231 qq137 qq233 qq235 (Cash.Proof.left1 _ _ _ _ _ qq236 qq237)
                                    have qq239 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨488, 0, 0⟩) (⟨488, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq140) rfl
                                    have qq240 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨488, 0, 0⟩) (⟨0, 976, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq234) (@Eq.refl Bool true)
                                    let qq241 := Cash.Proof.leaf ⟨488, 0, 0⟩ qq140
                                    let qq242 := Cash.Proof.leaf ⟨0, 976, 0⟩ qq234
                                    have qq243 := Cash.Proof.mulL _ _ _ _ _ _ qq239 qq240 (@Cash.Proof.aj ℝ qq6 qq241 qq242)
                                    have qq244 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq238)) qq243
                                    let qq252 := Cash.Proof.pre qq118 1 Cash.Proof.eps
                                    let qq253 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq252
                                    have qq254 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq253
                                    have qq255 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                    have qq256 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                    have qq257 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                    have qq258 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                    have qq259 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                    have qq260 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have qq261 := Cash.L.assemble _ _ _ _ _ _ qq83 qq83 (@Cash.Proof.hpos ℝ qq6 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq6 (⟨2, 0, 0⟩) rfl) qq259 qq260
                                    have qq262 := Cash.L.assemble _ _ _ _ _ _ qq261 qq83 (@Cash.Proof.hpos ℝ qq6 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq6 (⟨2, 0, 0⟩) rfl) qq257 qq258
                                    have qq263 := Cash.L.assemble _ _ _ _ _ _ qq262 qq262 (@Cash.Proof.hpos ℝ qq6 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq6 (⟨8, 0, 0⟩) rfl) qq255 qq256
                                    have qq264 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
                                    have qq265 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                    have qq266 := Cash.L.assemble _ _ _ _ _ _ qq263 qq264 (@Cash.Proof.hpos ℝ qq6 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq6 (⟨15625, 0, 0⟩) rfl) qq265 (@Cash.Proof.ajs ℝ _ _ _)
                                    have qq267 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                    have qq268 := Cash.Proof.left0 _ _ _ _ _ qq267 (@Cash.Proof.azl ℝ qq6 qq253)
                                    have qq269 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                    have qq270 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 0⟩) rfl)
                                    have qq271 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq6 (⟨1000000, 0, 0⟩) rfl) qq269 qq270
                                    have qq272 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                    have qq273 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq6 1000000) qq272
                                    have qq274 := @Cash.Proof.ajs ℝ qq6 qq253 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps)
                                    have qq275 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq118) qq273 qq274
                                    have qq276 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq275 (And.left (Dial.pay t.toDial))
                                    have qq277 := @Cash.Proof.cLeaf ℝ qq6 qq252 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have qq278 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq253 (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                      ⟨0, 1, 0⟩ qq252) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq267 qq277 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                    have qq279 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                    have qq280 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR ℝ qq6 qq252) (@Eq.refl Bool true)
                                    have qq281 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ qq252)
                                    have qq282 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq279 qq280 qq281) (Cash.L.negD _ _ 5 qq278 (Cash.L.packD _ _ qq276))
                                    have qq283 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have qq284 := @Cash.Proof.cLeaf ℝ qq6 qq252 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                    have qq285 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ qq252) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                      ⟨1, 0, 999999⟩ qq252) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq283 qq284 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                    have qq286 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                    have qq287 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq252) rfl
                                    have qq288 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq253
                                    have qq289 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 999999⟩ qq252) (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                      ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq253 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq253) qq286 qq287 qq288
                                    have qq290 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ qq6 (⟨1000000, 0, 0⟩) rfl) qq289 (Cash.L.negD _ _ _ qq285 qq282)
                                    have qq291 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have qq292 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                    let qq293 := Cash.Proof.pre (Cash.L.Lg qq253) 1 Cash.Proof.eps
                                    have qq294 := @Cash.Proof.cLeaf ℝ qq6 qq293 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have qq295 := Cash.Proof.both _ _ _ _ _ _ _ qq292 qq294 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                    have qq296 := Cash.Proof.both _ _ _ _ _ _ _ qq291 qq295 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                    let qq297 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨6, 0, 0⟩
                                      (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq293))
                                    have qq298 := Cash.L.negD _ _ _ qq296 (@Cash.L.topD ℝ qq6 qq297)
                                    have qq299 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have qq300 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                    let qq301 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq293
                                    have qq302 := Cash.Proof.left0 _ _ _ _ _ qq300 (@Cash.Proof.azl ℝ qq6 qq301)
                                    have qq303 := Cash.Proof.both _ _ _ _ _ _ _ qq299 qq302 (@Cash.Proof.azl ℝ qq6 qq301)
                                    have qq305 := fun (qq251 : Cash.L.D qq253 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq254 qq266 qq268 qq303 _ _ _ 7 qq251 qq271 qq290 qq298 (@Eq.refl Bool true)
                                    have qq306 := Cash.Proof.preB qq118 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                    have qq307 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq306 rfl
                                    have qq309 := fun (qq250 : Cash.L.D qq230 6) => Cash.L.Product.conflict _ _ _ qq307 _ _ _ (Cash.L.refute _ _ qq305) (Cash.L.refute _ _ qq305) qq250 (@Eq.refl Bool true)
                                    have qq311 := fun (qq249 : Cash.L.D qq136 6) => Cash.L.Product.conflict _ _ _ qq233 _ _ _ (Cash.L.refute _ _ qq309) (Cash.L.refute _ _ qq309) qq249 rfl
                                    have qq313 := fun (qq248 : Cash.L.D qq119 6) => Cash.L.Product.conflict _ _ _ qq139 _ _ _ (Cash.L.refute _ _ qq311) (Cash.L.refute _ _ qq311) qq248 rfl
                                    have qq315 := fun (qq247 : Cash.L.D qq121 6) => Cash.L.Product.conflict _ _ _ qq124 _ _ _ (Cash.L.refute _ _ qq313) (Cash.L.refute _ _ qq313) qq247 rfl
                                    have qq317 := fun (qq246 : Cash.L.D qq166 6) => Cash.L.Product.conflict _ _ _ qq169 _ _ _ (Cash.L.refute _ _ qq315) (Cash.L.refute _ _ qq315) qq246 rfl
                                    have qq318 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq6 qq118)
                                    have qq319 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq318 qq307) qq233
                                    have qq320 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq319 qq139) qq124
                                    have qq321 := @Cash.Proof.cLeaf ℝ qq6 qq165 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have qq322 := @Cash.Proof.normNeg ℝ _ (qq118 ^ 32 :) qq166 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq165) (Cash.Proof.powDouble _ _ _ _ qq320 qq169) qq321
                                    have qq323 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq3) qq322 (@Cash.Proof.ajs ℝ _ qq98 _)
                                    have qq324 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq323 (And.left (And.right (Dial.pay t.toDial)))
                                    have qq325 := @Cash.Proof.cLeaf ℝ qq6 qq165 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have qq326 := @Cash.Proof.cLeaf ℝ qq6 qq97 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have qq327 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq165) qq98 qq166 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq97) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq325 qq326 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                    have qq328 := @Cash.Proof.cLeaf ℝ qq6 qq97 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have qq329 := @Cash.Proof.left1 ℝ _ qq166 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq97) qq98 Cash.Proof.z qq166 qq328 (@Cash.Proof.azr ℝ qq6 qq166)
                                    have qq330 := @Cash.Proof.left1 ℝ _ qq172 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq99) qq208 Cash.Proof.z qq172 qq211 (@Cash.Proof.azr ℝ qq6 qq172)
                                    have qq332 := fun (qq245 : Cash.L.D (Cash.Proof.node qq172 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq99)) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq167
                                      (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq98) qq329 qq330 _ _ 6 _ (Cash.L.refute _ _ qq317) (@Cash.L.topD ℝ qq6 qq98) (Cash.L.negD _ _ 5 qq327 (Cash.L.packD _ _ qq324)) qq245 (@Eq.refl Bool true)
                                    have qq333 := Cash.L.negD _ _ _ (@Cash.Proof.both ℝ _ qq172 _ _ qq208 _ _ _ qq175 qq211 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)) (Cash.L.refute _ _ qq332)
                                    have qq334 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq171) qq208) Cash.Proof.Kind.ge qq333
                                    have qq335 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨61, 0, 0⟩) (⟨0, 61, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq171) rfl
                                    have qq336 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨61, 0, 0⟩) (⟨61, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq99) rfl
                                    have qq337 := Cash.Proof.mulL _ _ _ _ _ _ qq335 qq336 (@Cash.Proof.aj ℝ _ _ _)
                                    have qq338 := Cash.Proof.hmul _ _ _ _ _ qq334 (@Cash.Proof.hpos ℝ qq6 (⟨61, 0, 0⟩) rfl) qq337
                                    have qq339 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq244 qq338 (@Cash.Proof.left0 ℝ _ qq241 qq242 _ _ _ (@Cash.Proof.right1 ℝ _ _ _ qq241 _ _ (@Cash.Proof.aj ℝ _ qq241 _) (@Cash.Proof.aj ℝ _ _ _))
                                      (@Cash.Proof.aj ℝ _ _ qq242))
                                    have qq340 := @Cash.Proof.epsL ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                    have qq341 := Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) qq340 rfl
                                    have qq342 := @Cash.Proof.epsL ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                    have qq343 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) qq342 (@Eq.refl Bool true)
                                    have qq344 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                                    have qq345 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨17857, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                    have qq346 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ qq83 qq264 (@Cash.Proof.hpos ℝ qq6 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq6 (⟨15625, 0, 0⟩) rfl) qq341 qq343 (Cash.Proof.left1 _ _ _ _ _ qq344 qq345)
                                      (@Eq.refl Bool true)
                                    have qq347 := Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) qq88 rfl
                                    have qq348 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                    have qq349 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) qq348 (@Eq.refl Bool true)
                                    have qq350 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 248776, 17856⟩
                                      (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                    have qq351 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 17856⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq349 qq347 qq350) (Cash.L.packD _ _ qq346)
                                    have qq352 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                      ⟨0, 248776, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq351
                                    have qq353 := Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨1952, 0, 0⟩) (⟨0, 485610752, 17856⟩) qq88 rfl
                                    have qq354 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1952, 0, 0⟩) (⟨1952, 0, 0⟩) qq348 rfl
                                    have qq355 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1952, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 485610752, 17856⟩
                                      (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                    have qq356 := Cash.Proof.hmul _ _ _ _ _ qq352 (@Cash.Proof.hpos ℝ qq6 (⟨1952, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq354 qq353 qq355)
                                    have qq357 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq339 qq356 (@Cash.Proof.both ℝ _ _ qq242 _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                      (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.ajs ℝ _ qq242 _) (@Cash.Proof.aj ℝ _ _ _))
                                    have qq358 := @Cash.Proof.aLeaf ℝ qq6 qq99 (⟨1, 0, 0⟩) (⟨61, 0, 0⟩) (⟨62, 0, 0⟩) rfl
                                    let qq359 := Cash.Proof.leaf ⟨62, 0, 0⟩ qq99
                                    have qq360 := Cash.Proof.right1 _ _ _ _ _ qq358 (@Cash.Proof.aj ℝ qq6 qq241 qq359)
                                    let qq361 := Cash.Proof.node qq241 qq359
                                    have qq362 := @Cash.Proof.aj ℝ qq6 qq361 (Cash.Proof.leaf ⟨1952, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                    let qq363 := Cash.Proof.node qq361 (Cash.Proof.leaf ⟨1952, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                    have qq364 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq360 qq362) (@Cash.Proof.aj ℝ qq6 qq224 qq363)
                                    let qq365 := Cash.Proof.leaf ⟨0, 61, 0⟩ qq171
                                    let qq366 := Cash.Proof.node qq203 qq365
                                    let qq367 := Cash.Proof.node qq224 qq363
                                    have qq368 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq203 qq365) qq364 (@Cash.Proof.aj ℝ qq6 qq366 qq367)
                                    have qq369 := Cash.Proof.left1 _ _ _ _ _ qq368 (@Cash.Proof.aj ℝ _ qq103 _)
                                    have qq370 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq103 (Cash.Proof.node qq366 qq367)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 485610752, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq242)
                                    have qq372 := @Cash.Proof.cLeaf ℝ qq6 qq155 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                    have qq373 := @Cash.Proof.cLeaf ℝ qq6 qq171 (⟨61, 0, 0⟩) (⟨0, 61, 0⟩) rfl
                                    have qq374 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨4, 0, 0⟩ qq155) (Cash.Proof.leaf ⟨61, 0, 0⟩ qq171) qq203 qq365 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq372 qq373 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                    have qq375 := Cash.Proof.right0 _ _ _ _ _ qq374 (@Cash.Proof.azl ℝ qq6 qq367)
                                    let qq376 := Cash.Proof.node qq103 qq185
                                    have qq377 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq6 qq185 qq103) qq375 (@Cash.Proof.aj ℝ qq6 qq376 qq367)
                                    have qq378 := @Cash.Proof.ajs ℝ qq6 qq161 (Cash.Proof.leaf ⟨0, 485610752, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                    let qq379 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 485610752, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq161
                                    have qq380 := Cash.Proof.right0 _ _ _ _ _ qq378 (@Cash.Proof.aj ℝ qq6 qq379 qq242)
                                    have qq381 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq376 qq367) (Cash.Proof.node qq379 qq242)
                                    have qq383 := @Cash.Proof.cLeaf ℝ qq6 qq128 (⟨122, 0, 0⟩) (⟨0, 122, 0⟩) rfl
                                    have qq384 := @Cash.Proof.aLeaf ℝ qq6 qq102 (⟨31, 0, 0⟩) (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) rfl
                                    let qq385 := Cash.Proof.leaf ⟨32, 0, 0⟩ qq102
                                    have qq386 := Cash.Proof.left0 _ _ _ _ _ qq384 (@Cash.Proof.aj ℝ qq6 qq385 qq114)
                                    let qq387 := Cash.Proof.node qq385 qq114
                                    have qq388 := Cash.Proof.both _ _ _ _ _ _ _ qq386 qq383 (@Cash.Proof.azr ℝ qq6 qq387)
                                    have qq389 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨26077786394770181648379, 0, 13950781249⟩ Cash.Proof.eps) qq387
                                    have qq390 := @Cash.Proof.right0 ℝ _ qq204 qq207 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq110) Cash.Proof.z qq207 qq112 (@Cash.Proof.azl ℝ qq6 qq207)
                                    have qq391 := @Cash.Proof.cLeaf ℝ qq6 qq140 (⟨0, 488, 0⟩) (⟨488, 0, 0⟩) rfl
                                    have qq392 := @Cash.Proof.cLeaf ℝ qq6 qq99 (⟨0, 62, 0⟩) (⟨62, 0, 0⟩) rfl
                                    have qq393 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 488, 0⟩ qq140) (Cash.Proof.leaf ⟨0, 62, 0⟩ qq99) qq241 qq359 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq391 qq392 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                    have qq394 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1952, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                    have qq395 := @Cash.Proof.aj ℝ qq6 qq207 (Cash.Proof.leaf ⟨1952, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                    have qq396 := Cash.Proof.both _ _ _ _ _ _ _ qq390 (Cash.Proof.right0 _ _ _ _ _ qq393 qq394) qq395
                                    have qq397 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq388 qq389) qq396 (@Cash.Proof.aj ℝ _ _ _)
                                    have qq398 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 48156534523794048, 17856⟩) (⟨0, 485610752, 17856⟩)
                                      (⟨0, 48156535009404800, 17856⟩) rfl
                                    have qq399 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 48156535009404800, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq161
                                    let qq400 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 48156535009404800, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq161
                                    have qq401 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq398 qq399) (@Cash.Proof.aj ℝ qq6 qq400 qq242)
                                    have qq402 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨26077786394770181648379, 0, 13950781249⟩ Cash.Proof.eps) qq387) (Cash.Proof.node qq207 (Cash.Proof.leaf ⟨1952, 0, 0⟩
                                      (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) (Cash.Proof.node qq400 qq242)
                                    have qq404 := @Cash.Proof.hpos ℝ qq6 (⟨50000000, 0, 34657358⟩) rfl
                                    have qq405 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                    have qq406 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                    have qq407 := Cash.L.log2Lower _ _ qq83 (Cash.Proof.left0 _ _ _ _ _ qq405 qq406)
                                    have qq408 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have qq409 := Cash.Proof.both _ _ _ _ _ _ _ qq405 qq408 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                    have qq410 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                    have qq411 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) qq88 rfl
                                    have qq412 := Cash.Proof.mulL _ _ _ _ _ _ qq410 qq411 (@Cash.Proof.aj ℝ _ _ _)
                                    have qq413 := Cash.L.posScaleD _ _ _ 2 qq404 qq412 (Cash.L.negD _ _ 1 qq409 (Cash.L.packD _ _ qq407))
                                    have qq414 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                    have qq415 := Cash.Proof.both _ _ _ _ _ _ _ qq283 qq414 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                    have qq416 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ qq415 qq413)
                                    have qq417 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨26077786394770181648379, 0, 13950781249⟩) (⟨0, 26077786394770181648379, 13950781249⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                    have qq418 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨26077786394770181648379, 0, 13950781249⟩) (⟨48156535218545984, 0, 17856⟩) qq88 rfl
                                    have qq419 := Cash.Proof.mulL _ _ _ _ _ _ qq417 qq418 (@Cash.Proof.aj ℝ _ _ _)
                                    have qq420 := @Cash.Proof.aLeaf ℝ qq6 qq102 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have qq421 := @Cash.Proof.cLeaf ℝ qq6 qq102 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let qq422 := Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps
                                    let qq423 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq422
                                    have qq424 := Cash.Proof.left0 _ _ _ _ _ qq421 (@Cash.Proof.azl ℝ qq6 qq423)
                                    have qq425 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq28) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq26) qq59 qq420 qq424
                                    have qq426 := @Cash.Proof.cLeaf ℝ qq6 qq422 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have qq427 := Cash.Proof.both _ _ _ _ _ _ _ qq421 qq426 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                    have qq428 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq102) rfl
                                    have qq429 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq422) rfl
                                    let qq430 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq422
                                    have qq431 := Cash.Proof.mulL _ _ _ _ _ _ qq428 qq429 (@Cash.Proof.aj ℝ qq6 qq103 qq430)
                                    have qq432 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq431 (Cash.L.negD _ _ 4 qq427 (Cash.L.packD _ _ qq425))
                                    have qq433 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq103 qq430) Cash.Proof.Kind.eq qq432
                                    have qq434 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq102) rfl
                                    have qq435 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq422) rfl
                                    let qq436 := Cash.Proof.leaf ⟨0, 32, 0⟩ qq102
                                    have qq437 := @Cash.Proof.aj ℝ qq6 qq436 (Cash.Proof.leaf ⟨16, 0, 0⟩ qq422)
                                    have qq438 := Cash.Proof.heqMul _ _ _ qq433 (Cash.Proof.mulL _ _ _ _ _ _ qq434 qq435 qq437)
                                    have qq439 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq416 qq93 qq419) qq438 (@Cash.Proof.both ℝ _ _ _ qq436 _ _ _ _ (@Cash.Proof.aj ℝ _ _ qq436) (@Cash.Proof.aj ℝ _ _ _)
                                      (@Cash.Proof.aj ℝ _ _ _))
                                    have qq440 := @Cash.Proof.aLeaf ℝ qq6 qq422 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have qq441 := @Cash.Proof.cLeaf ℝ qq6 qq422 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have qq442 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq152)
                                    have qq443 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq26) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq24) qq62 qq440 (Cash.Proof.left0 _ _ _ _ _ qq441 qq442)
                                    have qq444 := @Cash.Proof.cLeaf ℝ qq6 qq152 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have qq445 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq422) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq152) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq422) (Cash.Proof.leaf
                                      ⟨0, 1, 0⟩ qq152) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq441 qq444 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                    have qq446 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq422) rfl
                                    have qq447 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq152) rfl
                                    let qq448 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq152
                                    have qq449 := Cash.Proof.mulL _ _ _ _ _ _ qq446 qq447 (@Cash.Proof.aj ℝ qq6 qq423 qq448)
                                    have qq450 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq449 (Cash.L.negD _ _ 4 qq445 (Cash.L.packD _ _ qq443))
                                    have qq451 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq423 qq448) Cash.Proof.Kind.eq qq450
                                    have qq452 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq422) rfl
                                    have qq453 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq152) rfl
                                    let qq454 := Cash.Proof.leaf ⟨8, 0, 0⟩ qq152
                                    have qq455 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 16, 0⟩ qq422) qq454
                                    have qq456 := Cash.Proof.heqMul _ _ _ qq451 (Cash.Proof.mulL _ _ _ _ _ _ qq452 qq453 qq455)
                                    have qq457 := @Cash.Proof.cLeaf ℝ qq6 qq422 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                    have qq458 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨48156535218545984, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                    have qq459 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨48156535218545984, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq454
                                    have qq460 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq457 qq458) qq459
                                    have qq461 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 26077786394770181648379, 13950781249⟩ Cash.Proof.eps) qq436) (Cash.Proof.node (Cash.Proof.leaf ⟨48156535218545984, 0, 17856⟩
                                      (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq454)
                                    have qq462 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq439 qq456 (Cash.Proof.left1 _ _ _ _ _ qq460 qq461)
                                    have qq465 := fun (qq463 : Cash.L.D qq297 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq254 qq266 qq268 qq303 _ _ _ 2 (@Cash.L.topD ℝ qq6 qq253) qq271 qq290 (@Cash.L.negD ℝ _ qq297 _ 1 qq296 qq463) rfl
                                    have qq466 := Cash.L.negD _ _ _ qq296 (Cash.L.refute _ _ qq465)
                                    have qq467 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node
                                      (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq301)) Cash.Proof.Kind.ge qq466
                                    have qq468 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1952, 0, 0⟩) (⟨0, 1952, 0⟩) qq348 rfl
                                    have qq469 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨1952, 0, 0⟩) (⟨0, 11712, 0⟩) qq88 rfl
                                    have qq470 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1952, 0, 0⟩) (⟨1952, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq293) rfl
                                    have qq471 := Cash.Proof.mulL _ _ _ _ _ _ qq469 qq470 (@Cash.Proof.aj ℝ _ _ _)
                                    have qq472 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1952, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf
                                      ⟨0, 11712, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1952, 0, 0⟩ qq293))
                                    have qq473 := Cash.Proof.hmul _ _ _ _ _ qq467 (@Cash.Proof.hpos ℝ qq6 (⟨1952, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq468 qq471 qq472)
                                    have qq474 := @Cash.Proof.aLeaf ℝ qq6 qq293 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have qq475 := @Cash.Proof.cLeaf ℝ qq6 qq293 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have qq476 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq234)
                                    have qq477 := Cash.L.sqLinked _ _ _ _ _ _ qq254 qq231 qq307 qq474 (Cash.Proof.left0 _ _ _ _ _ qq475 qq476)
                                    have qq478 := @Cash.Proof.cLeaf ℝ qq6 qq234 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have qq479 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq293) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq234) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq293) (Cash.Proof.leaf
                                      ⟨0, 1, 0⟩ qq234) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq475 qq478 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                    have qq480 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq293) rfl
                                    have qq481 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq234) rfl
                                    let qq482 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq234
                                    have qq483 := Cash.Proof.mulL _ _ _ _ _ _ qq480 qq481 (@Cash.Proof.aj ℝ qq6 qq301 qq482)
                                    have qq484 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq483 (Cash.L.negD _ _ 4 qq479 (Cash.L.packD _ _ qq477))
                                    have qq485 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq301 qq482) Cash.Proof.Kind.eq qq484
                                    have qq486 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1952, 0⟩) (⟨0, 1952, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq293) rfl
                                    have qq487 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1952, 0⟩) (⟨976, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq234) rfl
                                    let qq488 := Cash.Proof.leaf ⟨976, 0, 0⟩ qq234
                                    have qq489 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1952, 0⟩ qq293) qq488
                                    have qq490 := Cash.Proof.heqMul _ _ _ qq485 (Cash.Proof.mulL _ _ _ _ _ _ qq486 qq487 qq489)
                                    have qq491 := @Cash.Proof.cLeaf ℝ qq6 qq293 (⟨1952, 0, 0⟩) (⟨0, 1952, 0⟩) rfl
                                    have qq492 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 1952, 0⟩ qq293) qq488 (Cash.Proof.leaf ⟨1952, 0, 0⟩ qq293) Cash.Proof.z qq488 qq491 (@Cash.Proof.azl ℝ qq6 qq488)
                                    have qq493 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 11712, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq488
                                    have qq494 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1952, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf
                                      ⟨0, 11712, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq488)
                                    have qq495 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq492 qq493) qq494
                                    have qq496 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq473 qq490 qq495
                                    have qq498 := @Cash.Proof.cLeaf ℝ qq6 qq10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have qq499 := @Cash.Proof.left1 ℝ _ qq18 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq10) qq11 Cash.Proof.z qq18 qq498 (@Cash.Proof.azr ℝ qq6 qq18)
                                    have qq500 := @Cash.Proof.cLeaf ℝ qq6 qq12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have qq501 := Cash.Proof.left1 _ _ _ _ _ qq500 (@Cash.Proof.azr ℝ qq6 qq114)
                                    have qq504 := @Cash.Proof.cLeaf ℝ qq6 qq113 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have qq505 := Cash.Proof.both _ _ _ _ _ _ _ qq504 qq500 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                    let qq507 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq113
                                    let qq508 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq12
                                    let qq511 := Cash.Proof.node qq436 qq507
                                    have qq512 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 26077786394770181648379, 13950781249⟩ Cash.Proof.eps) qq511
                                    have qq513 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq436 qq507) qq512
                                    let qq514 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 26077786394770181648379, 13950781249⟩ Cash.Proof.eps) qq511
                                    have qq515 := @Cash.Proof.aj ℝ qq6 qq514 (Cash.Proof.leaf ⟨0, 1952, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                    have qq516 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨48156535218545984, 0, 17856⟩) (⟨0, 11712, 0⟩)
                                      (⟨48156535009404800, 0, 17856⟩) rfl
                                    have qq517 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨48156535009404800, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq454
                                    let qq518 := Cash.Proof.node (Cash.Proof.leaf ⟨48156535009404800, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq454
                                    let qq519 := Cash.Proof.node qq488 qq508
                                    have qq520 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq516 qq517) (@Cash.Proof.aj ℝ qq6 qq518 qq519)
                                    have qq521 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq514 (Cash.Proof.leaf ⟨0, 1952, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                      (Cash.Proof.node qq518 qq519)
                                    have qq522 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq513 qq515) qq520 qq521
                                    have qq524 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨26077786394770181648379, 0, 13950781249⟩) (⟨0, 26077786394770181648379, 13950781249⟩) rfl
                                    have qq525 := @Cash.Proof.cLeaf ℝ qq6 qq102 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                    have qq526 := @Cash.Proof.both ℝ _ qq385 qq114 qq436 qq507 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq525 qq504 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                    have qq527 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨26077786394770181648379, 0, 13950781249⟩ Cash.Proof.eps) qq387 (Cash.Proof.leaf
                                      ⟨0, 26077786394770181648379, 13950781249⟩ Cash.Proof.eps) qq511 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq524 qq526 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                    have qq528 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1952, 0, 0⟩) (⟨0, 1952, 0⟩) rfl
                                    have qq529 := Cash.Proof.left1 _ _ _ _ _ qq528 (@Cash.Proof.azr ℝ qq6 qq207)
                                    have qq530 := Cash.Proof.both _ _ _ _ _ _ _ qq527 qq529 (@Cash.Proof.azl ℝ qq6 qq207)
                                    have qq531 := @Cash.Proof.cLeaf ℝ qq6 qq234 (⟨0, 976, 0⟩) (⟨976, 0, 0⟩) rfl
                                    have qq532 := @Cash.Proof.right0 ℝ _ qq488 qq508 qq242 Cash.Proof.z qq508 qq531 (@Cash.Proof.azl ℝ qq6 qq508)
                                    have qq533 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 48156535009404800, 17856⟩) (⟨48156535009404800, 0, 17856⟩) rfl
                                    have qq534 := @Cash.Proof.cLeaf ℝ qq6 qq152 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                    have qq535 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 48156535009404800, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq161 (Cash.Proof.leaf
                                      ⟨48156535009404800, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq454 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq533 qq534
                                      (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                    have qq536 := Cash.Proof.both _ _ _ _ _ _ _ qq535 qq532 (@Cash.Proof.azl ℝ qq6 qq508)
                                    have qq537 := @Cash.Proof.both ℝ _ (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨26077786394770181648379, 0, 13950781249⟩ Cash.Proof.eps) qq387) (Cash.Proof.node qq207 (Cash.Proof.leaf ⟨1952, 0, 0⟩
                                      (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) (Cash.Proof.node qq400 qq242) (Cash.Proof.node qq514 (Cash.Proof.leaf ⟨0, 1952, 0⟩ (Cash.Proof.pre
                                      (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node qq518 qq519) qq207 qq508 (Cash.Proof.node qq207 qq508) qq530 qq536 (@Cash.Proof.aj ℝ qq6 qq207 qq508)
                                    have qq539 := @Cash.Proof.cLeaf ℝ qq6 qq8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have qq540 := Cash.Proof.both _ _ _ _ _ _ _ qq539 qq500 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                    have qq542 := fun (qq1 : (¬qq3 ^ 3 ≤ qq4 :)) => have qq43 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq39 qq41 qq42) (@Cash.Proof.negLE ℝ _ _ qq4 qq1) :);
                                      have qq45 := (fun (qq30 : Cash.L.D qq7 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq7) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq11)
                                      (@Cash.Proof.left1 ℝ _ qq7 _ qq11 _ qq7 (@Cash.Proof.cLeaf ℝ _ qq10 _ _ rfl) (@Cash.Proof.azr ℝ _ qq7)) (@Cash.Proof.left1 ℝ _ qq9 qq13 _ _ qq9 (@Cash.Proof.cLeaf ℝ _ qq12 _ _ rfl)
                                      (@Cash.Proof.azr ℝ _ qq9)) _ 5 1 _ qq30 (Cash.L.packD _ _ qq33) (Cash.L.packD _ _ qq43) (@Cash.L.topD ℝ qq6 qq14) rfl :); have qq47 := (fun (qq27 : Cash.L.D qq28 6) => Cash.L.Product.conflict _ _ _
                                      (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq3 _ _ _ 2 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ 5 _ qq27 (Cash.L.packD _ _ qq29) (Cash.L.refute _ _ qq45) rfl :); have qq49 := (fun
                                      (qq25 : Cash.L.D qq26 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq3 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq47)
                                      (Cash.L.refute _ _ qq47) qq25 rfl :); have qq51 := (fun (qq23 : Cash.L.D qq24 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq3 _ _ _ 4 4
                                      (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq49) (Cash.L.refute _ _ qq49) qq23 rfl :); have qq53 := (fun (qq21 : Cash.L.D qq22 6) => Cash.L.Product.conflict _ _ _
                                      (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq3 _ _ _ 8 8 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq51) (Cash.L.refute _ _ qq51) qq21 rfl :); have qq55 := (fun
                                      (qq19 : Cash.L.D qq20 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq3 _ _ _ 16 16 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq53)
                                      (Cash.L.refute _ _ qq53) qq19 rfl :); have qq57 := (fun (qq16 : Cash.L.D qq18 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ qq17 _ _ _ (@Cash.Proof.preB ℝ _ qq3 _ _ _ 32 32
                                      (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq55) (Cash.L.refute _ _ qq55) qq16 rfl :); have qq78 := (fun (qq15 : Cash.L.D qq11 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                      (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq11) (@Cash.Proof.left1 ℝ _ _ _ qq11 _ _ (@Cash.Proof.cLeaf ℝ _ qq10 _ _ rfl) (@Cash.Proof.azr ℝ _ _))
                                      (@Cash.Proof.left1 ℝ _ _ qq13 _ _ _ (@Cash.Proof.cLeaf ℝ _ qq12 _ _ rfl) (@Cash.Proof.azr ℝ _ _)) _ _ 6 _ (Cash.L.refute _ _ qq57) qq15 qq76 (@Cash.L.topD ℝ _ _) rfl :); have qq80 := (fun
                                      (qq5 : Cash.L.D qq14 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq7) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq11)
                                      (@Cash.Proof.left1 ℝ _ qq7 _ qq11 _ qq7 (@Cash.Proof.cLeaf ℝ _ qq10 _ _ rfl) (@Cash.Proof.azr ℝ _ qq7)) (@Cash.Proof.left1 ℝ _ qq9 qq13 _ _ qq9 (@Cash.Proof.cLeaf ℝ _ qq12 _ _ rfl)
                                      (@Cash.Proof.azr ℝ _ qq9)) _ _ 1 _ (@Cash.L.topD ℝ qq6 qq7) (Cash.L.refute _ _ qq78) (Cash.L.packD _ _ qq43) qq5 rfl :); have qq81 := (@Cash.L.unpackD ℝ qq6 qq14 Cash.Proof.Kind.gt
                                      (Cash.L.refute _ _ qq80) :); have qq215 := (@Cash.L.weaken ℝ _ qq7 1 3 rfl (Cash.L.refute _ _ qq45) :); have qq222 := (fun (qq206 : Cash.L.D qq209 3) => Cash.L.orClash _ _ _ _ qq214 qq215
                                      (Cash.L.negD _ _ _ qq220 qq206) :); have qq223 := (@Cash.L.unpackD ℝ qq6 qq209 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq222) :); have qq229 := (Cash.Proof.hadd _ _ _ _ _
                                      (Cash.Proof.heqMul _ _ _ qq200 qq205) qq223 (Cash.Proof.right1 _ _ _ _ _ qq227 qq228) :); have qq371 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ qq229 qq357
                                      (Cash.Proof.right0 _ _ _ _ _ qq369 qq370) :); have qq382 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ qq188 qq371 (Cash.Proof.both _ _ _ _ _ _ _ qq377 qq380 qq381) :);
                                      have qq403 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq151 qq382 (Cash.Proof.both _ _ _ _ _ _ _ qq397 qq401 qq402) :); have qq503 := (fun (qq497 : Cash.L.D
                                      (Cash.Proof.node qq114 qq13) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq18) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq11) qq499 qq501 _ _ 6 _
                                      (Cash.L.refute _ _ qq57) (@Cash.L.topD ℝ qq6 qq11) qq76 qq497 (@Eq.refl Bool true) :); have qq506 := (Cash.L.negD _ _ _ qq505 (Cash.L.refute _ _ qq503) :); have qq509 := (@Cash.L.unpackD ℝ qq6
                                      (Cash.Proof.node qq507 qq508) Cash.Proof.Kind.ge qq506 :); have qq510 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq496 qq509 (@Cash.Proof.both ℝ _ _ _ qq507 qq508 _ _ _ (@Cash.Proof.ajs ℝ _ _ qq507)
                                      (@Cash.Proof.left1 ℝ _ _ qq488 qq508 _ _ (@Cash.Proof.aj ℝ _ qq488 qq508) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                      have qq523 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq462 qq510 qq522 :); have qq538 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq403 qq523 qq537 :);
                                      have qq541 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq81 qq538 qq540 :); (Cash.Proof.hfalse qq541 :)
                                    exact Classical.byContradiction qq542))
  | win j => exact (t.demand j).src_le
  | nil a => exact a.property

lemma supply_cost : ∀ k, (q.supplier k).ht ≤ (t.I.M:ℝ)^4
  | .mark (.mask none) => q.m.cost.le.trans (by positivity)
  | .mark (.mask (some u)) => (q.mask_cost C u).trans
      ((add_le_add_left (t.item u).h_le _).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                      let qq2 := t.toDial
                                                      let qq3 := qq2.I
                                                      let qq4 : ℝ := Nat.cast qq3.G
                                                      let qq5 : ℝ := Nat.cast qq2.N
                                                      let qq6 := qq5⁻¹
                                                      let qq7 : ℝ := Nat.cast qq3.M
                                                      let qq8 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                      have qq9 := Cash.Proof.preB qq4 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps)
                                                      have qq10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq9 rfl
                                                      let qq11 := Cash.Proof.pre qq6 1 Cash.Proof.eps
                                                      have qq12 := Cash.Proof.preL qq4 _ _ _ 4 (@Cash.Proof.epsL ℝ qq8 qq11)
                                                      have qq13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq12 (@Eq.refl Bool true)
                                                      let qq14 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 8 Cash.Proof.eps)
                                                      let qq15 := Cash.Proof.pre qq4 4 qq11
                                                      have qq16 := @Cash.Proof.aj ℝ qq8 qq14 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq15)
                                                      have qq17 := @Cash.Proof.mulR _ qq8 _ _ _ _ _ _ qq10 qq13 qq16
                                                      have qq18 := @Cash.Proof.preR ℝ _ qq4 qq11 Cash.Proof.eps qq11 4 (@Cash.Proof.epsR ℝ qq8 qq11)
                                                      have qq19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq18 (@Eq.refl Bool true)
                                                      have qq20 := Cash.Proof.preB qq6 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps)
                                                      have qq21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq20 rfl
                                                      let qq22 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq6 2 Cash.Proof.eps)
                                                      have qq23 := @Cash.Proof.ajs ℝ qq8 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq15) qq22
                                                      have qq24 := Cash.Proof.mulL _ _ _ _ _ _ qq17 (Cash.Proof.mulR _ _ _ _ _ _ qq19 qq21 qq23) (@Cash.Proof.both ℝ _ qq14 _ qq22 _ _ _ _ (@Cash.Proof.aj ℝ _ qq14 qq22)
                                                        (@Cash.Proof.cLeaf ℝ _ qq15 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _))
                                                      let qq26 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 4 Cash.Proof.eps)
                                                      let qq27 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq11
                                                      let qq28 := Cash.Proof.node qq26 qq27
                                                      have qq29 := Cash.Proof.preB qq7 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps)
                                                      have qq30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq29 rfl
                                                      have qq31 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq8 qq4)
                                                      have qq32 := Cash.Proof.preB qq4 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps)
                                                      have qq33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq32 rfl
                                                      have qq34 := Cash.Proof.preB qq4 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps)
                                                      have qq35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq34 rfl
                                                      have qq36 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq31 qq33) qq35
                                                      have qq37 := Cash.Proof.normAdd _ _ _ _ _ qq36 (@Cash.Proof.normAtom ℝ qq8 qq6) (@Cash.Proof.aj ℝ qq8 qq26 qq27)
                                                      have qq38 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq8 qq7)
                                                      have qq39 := Cash.Proof.preB qq7 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps)
                                                      have qq40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq39 rfl
                                                      have qq41 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq38 qq40) qq30
                                                      let qq42 := Cash.Proof.pre qq7 4 Cash.Proof.eps
                                                      have qq43 := @Cash.Proof.cLeaf ℝ qq8 qq42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq44 := Cash.Proof.normSub _ _ _ _ _ qq37 (Cash.Proof.normNeg _ _ _ qq41 qq43) (@Cash.Proof.left0 ℝ _ qq26 qq27 _ _ _ (@Cash.Proof.aj ℝ _ qq26 _) (@Cash.Proof.aj ℝ _ _ qq27))
                                                      let qq46 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq42
                                                      have qq47 := @Cash.Proof.cLeaf ℝ qq8 qq42 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have qq48 := @Cash.Proof.left1 ℝ _ qq26 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq42) qq46 Cash.Proof.z qq26 qq47 (@Cash.Proof.azr ℝ qq8 qq26)
                                                      have qq49 := Cash.Proof.left0 _ _ _ _ _ qq48 (@Cash.Proof.aj ℝ qq8 qq26 qq27)
                                                      let qq50 := Cash.Proof.pre (Cash.L.Lg qq46) 1 Cash.Proof.eps
                                                      have qq51 := @Cash.Proof.cLeaf ℝ qq8 qq50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      let qq52 := Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps
                                                      let qq53 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq52
                                                      have qq54 := Cash.Proof.left1 _ _ _ _ _ qq51 (@Cash.Proof.azr ℝ qq8 qq53)
                                                      let qq55 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq50
                                                      let qq56 := Cash.Proof.node qq53 qq55
                                                      have qq59 := @Cash.Proof.hpos ℝ qq8 (⟨100000000, 0, 69314718⟩) rfl
                                                      have qq60 := @Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                      have qq61 := @Cash.Proof.cLeaf ℝ qq8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have qq62 := @Cash.Proof.azr ℝ qq8 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                      have qq63 := Cash.L.log2Upper _ _ qq60 (Cash.Proof.left1 _ _ _ _ _ qq61 qq62)
                                                      have qq64 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps) rfl
                                                      have qq65 := @Cash.Proof.epsR ℝ qq8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                      have qq66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) qq65 rfl
                                                      have qq67 := Cash.Proof.mulL _ _ _ _ _ _ qq64 qq66 (@Cash.Proof.aj ℝ _ _ _)
                                                      have qq68 := Cash.L.posScaleD _ _ _ 1 qq59 qq67 (Cash.L.packD _ _ qq63)
                                                      have qq69 := @Cash.L.unpackD ℝ qq8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                        ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq68
                                                      have qq70 := @Cash.Proof.hpos ℝ qq8 (⟨7695015438897743733077, 0, 996484374⟩) rfl
                                                      have qq71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7695015438897743733077, 0, 996484374⟩) (⟨7695015438897743733077, 0, 996484374⟩) (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps) rfl
                                                      have qq72 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨7695015438897743733077, 0, 996484374⟩) (⟨0, 28419994782894848, 2550⟩) qq65 rfl
                                                      have qq73 := Cash.Proof.mulL _ _ _ _ _ _ qq71 qq72 (@Cash.Proof.aj ℝ _ _ _)
                                                      have qq74 := @Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
                                                      have qq75 := @Cash.Proof.epsL ℝ qq8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                      have qq76 := Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) qq75 rfl
                                                      have qq77 := @Cash.Proof.epsL ℝ qq8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                      have qq78 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) qq77 (@Eq.refl Bool true)
                                                      have qq79 := @Cash.Proof.cLeaf ℝ qq8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                                                      have qq80 := @Cash.Proof.azr ℝ qq8 (Cash.Proof.leaf ⟨17857, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      have qq81 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ qq60 qq74 (@Cash.Proof.hpos ℝ qq8 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq8 (⟨15625, 0, 0⟩) rfl) qq76 qq78
                                                        (Cash.Proof.left1 _ _ _ _ _ qq79 qq80) (@Eq.refl Bool true)
                                                      have qq82 := Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) qq65 rfl
                                                      have qq83 := @Cash.Proof.epsR ℝ qq8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                      have qq84 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) qq83 (@Eq.refl Bool true)
                                                      have qq85 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                        ⟨0, 248776, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      have qq86 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq8 (⟨1, 0, 17856⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq84 qq82 qq85) (Cash.L.packD _ _ qq81)
                                                      have qq87 := @Cash.L.unpackD ℝ qq8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                        (Cash.Proof.leaf ⟨0, 248776, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq86
                                                      have qq88 := Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨8064, 0, 0⟩) (⟨0, 286589952, 2550⟩) qq65 rfl
                                                      have qq89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8064, 0, 0⟩) (⟨8064, 0, 0⟩) qq83 rfl
                                                      have qq90 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.leaf ⟨8064, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                        ⟨0, 286589952, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      have qq91 := Cash.Proof.hmul _ _ _ _ _ qq87 (@Cash.Proof.hpos ℝ qq8 (⟨8064, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq89 qq88 qq90)
                                                      let qq92 := qq3.L
                                                      let qq93 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq92 8 Cash.Proof.eps)
                                                      let qq94 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq92 16 Cash.Proof.eps)
                                                      have qq95 := Cash.Proof.preB qq92 _ _ _ 8 8 (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps)
                                                      have qq96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq95 rfl
                                                      let qq97 := Cash.Proof.pre (Cash.L.Lg qq93) 1 Cash.Proof.eps
                                                      have qq98 := @Cash.Proof.aLeaf ℝ qq8 qq97 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have qq99 := @Cash.Proof.cLeaf ℝ qq8 qq97 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      let qq100 := Cash.Proof.pre (Cash.L.Lg qq94) 1 Cash.Proof.eps
                                                      let qq101 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq100
                                                      have qq102 := Cash.Proof.left1 _ _ _ _ _ qq99 (@Cash.Proof.azr ℝ qq8 qq101)
                                                      have qq103 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq93) (@Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq94) qq96 qq98 qq102
                                                      have qq104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨504, 0, 0⟩) (⟨504, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq100) (@Eq.refl Bool true)
                                                      have qq105 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨504, 0, 0⟩) (⟨0, 1008, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq97) (@Eq.refl Bool true)
                                                      let qq106 := Cash.Proof.leaf ⟨504, 0, 0⟩ qq100
                                                      let qq107 := Cash.Proof.leaf ⟨0, 1008, 0⟩ qq97
                                                      have qq108 := Cash.Proof.mulL _ _ _ _ _ _ qq104 qq105 (@Cash.Proof.aj ℝ qq8 qq106 qq107)
                                                      have qq109 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq103)) qq108
                                                      have qq110 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq91 qq109 (@Cash.Proof.both ℝ _ _ _ qq106 qq107 _ _ _ (@Cash.Proof.aj ℝ _ _ qq106) (@Cash.Proof.ajs ℝ _ _ qq107)
                                                        (@Cash.Proof.aj ℝ _ _ _))
                                                      let qq111 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 2 Cash.Proof.eps)
                                                      have qq112 := @Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq111
                                                      let qq113 := Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps
                                                      have qq114 := @Cash.Proof.aLeaf ℝ qq8 qq113 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have qq115 := @Cash.Proof.cLeaf ℝ qq8 qq113 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      let qq116 := Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps
                                                      let qq117 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq116
                                                      have qq118 := Cash.Proof.left1 _ _ _ _ _ qq115 (@Cash.Proof.azr ℝ qq8 qq117)
                                                      have qq119 := Cash.L.sqLinked _ _ _ _ _ _ qq112 (@Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq26) qq35 qq114 qq118
                                                      have qq120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨63, 0, 0⟩) (⟨63, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq116) (@Eq.refl Bool true)
                                                      have qq121 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨63, 0, 0⟩) (⟨0, 126, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq113) (@Eq.refl Bool true)
                                                      let qq122 := Cash.Proof.leaf ⟨63, 0, 0⟩ qq116
                                                      have qq123 := @Cash.Proof.aj ℝ qq8 qq122 (Cash.Proof.leaf ⟨0, 126, 0⟩ qq113)
                                                      have qq124 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq119)) (Cash.Proof.mulL _ _ _ _ _ _ qq120 qq121 qq123)
                                                      let qq125 := Cash.Proof.pre qq4 1 Cash.Proof.eps
                                                      let qq126 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq125
                                                      have qq127 := @Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq126
                                                      let qq128 := Cash.Proof.pre (Cash.L.Lg qq126) 1 Cash.Proof.eps
                                                      have qq129 := @Cash.Proof.aLeaf ℝ qq8 qq128 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have qq130 := @Cash.Proof.cLeaf ℝ qq8 qq128 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have qq131 := @Cash.Proof.azr ℝ qq8 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq113)
                                                      have qq132 := Cash.L.sqLinked _ _ _ _ _ _ qq127 qq112 qq33 qq129 (Cash.Proof.left1 _ _ _ _ _ qq130 qq131)
                                                      have qq133 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨126, 0, 0⟩) (⟨126, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq113) rfl
                                                      have qq134 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨126, 0, 0⟩) (⟨0, 252, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq128) rfl
                                                      let qq135 := Cash.Proof.leaf ⟨0, 252, 0⟩ qq128
                                                      have qq136 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.leaf ⟨126, 0, 0⟩ qq113) qq135
                                                      have qq137 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq132)) (Cash.Proof.mulL _ _ _ _ _ _ qq133 qq134 qq136)
                                                      have qq138 := Cash.Proof.hadd _ _ _ _ _ qq124 qq137 (@Cash.Proof.right0 ℝ _ _ qq135 _ qq122 _ (@Cash.Proof.left1 ℝ _ qq122 _ _ _ qq122 (@Cash.Proof.cLeaf ℝ _ qq113 _ _
                                                        (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ qq122)) (@Cash.Proof.aj ℝ _ qq122 qq135))
                                                      have qq139 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq110 qq138 (@Cash.Proof.both ℝ _ _ _ qq122 qq135 _ _ _ (@Cash.Proof.aj ℝ _ _ qq122)
                                                        (@Cash.Proof.left1 ℝ _ qq107 _ qq135 _ _ (@Cash.Proof.ajs ℝ _ _ qq135) (@Cash.Proof.aj ℝ _ qq107 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                      let qq140 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨8064, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq106) qq122
                                                      have qq141 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.leaf ⟨7695015438897743733077, 0, 996484374⟩ Cash.Proof.eps) qq140
                                                      have qq142 := @Cash.Proof.aLeaf ℝ qq8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 28419994782894848, 2550⟩) (⟨0, 286589952, 2550⟩)
                                                        (⟨0, 28419995069484800, 2550⟩) rfl
                                                      have qq143 := @Cash.Proof.aj ℝ qq8 qq135 (Cash.Proof.leaf ⟨0, 28419995069484800, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      let qq144 := Cash.Proof.node qq135 (Cash.Proof.leaf ⟨0, 28419995069484800, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      have qq145 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq142 qq143) (@Cash.Proof.aj ℝ qq8 qq107 qq144)
                                                      have qq146 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.node (Cash.Proof.leaf ⟨7695015438897743733077, 0, 996484374⟩ Cash.Proof.eps) qq140) (Cash.Proof.node qq107 qq144)
                                                      have qq147 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq69 qq70 qq73) qq139 (Cash.Proof.both _ _ _ _ _ _ _ qq141 qq145 qq146)
                                                      let qq148 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 16 Cash.Proof.eps)
                                                      have qq149 := @Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq148
                                                      have qq150 := Cash.Proof.preB qq4 _ _ _ 8 8 (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps)
                                                      have qq151 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq150 rfl
                                                      let qq152 := Cash.Proof.pre (Cash.L.Lg qq14) 1 Cash.Proof.eps
                                                      have qq153 := @Cash.Proof.aLeaf ℝ qq8 qq152 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have qq154 := @Cash.Proof.cLeaf ℝ qq8 qq152 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      let qq155 := Cash.Proof.pre (Cash.L.Lg qq148) 1 Cash.Proof.eps
                                                      let qq156 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq155
                                                      have qq157 := Cash.Proof.left1 _ _ _ _ _ qq154 (@Cash.Proof.azr ℝ qq8 qq156)
                                                      have qq158 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq14) qq149 qq151 qq153 qq157
                                                      have qq159 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq155) (@Eq.refl Bool true)
                                                      have qq160 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq152) rfl
                                                      let qq161 := Cash.Proof.leaf ⟨16, 0, 0⟩ qq155
                                                      let qq162 := Cash.Proof.leaf ⟨0, 32, 0⟩ qq152
                                                      have qq163 := Cash.Proof.mulL _ _ _ _ _ _ qq159 qq160 (@Cash.Proof.aj ℝ qq8 qq161 qq162)
                                                      have qq164 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq158)) qq163
                                                      have qq165 := @Cash.Proof.aLeaf ℝ qq8 qq100 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      let qq166 := Cash.Proof.pre qq92 32 Cash.Proof.eps
                                                      let qq167 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq166
                                                      have qq168 := @Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq167
                                                      have qq169 := Cash.Proof.preB qq92 _ _ _ 16 16 (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps)
                                                      have qq170 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq169 rfl
                                                      have qq171 := @Cash.Proof.cLeaf ℝ qq8 qq100 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      let qq172 := Cash.Proof.pre (Cash.L.Lg qq167) 1 Cash.Proof.eps
                                                      let qq173 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq172
                                                      have qq174 := Cash.Proof.left0 _ _ _ _ _ qq171 (@Cash.Proof.azl ℝ qq8 qq173)
                                                      have qq175 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq94) qq168 qq170 qq165 qq174
                                                      have qq176 := @Cash.Proof.cLeaf ℝ qq8 qq172 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq177 := Cash.Proof.both _ _ _ _ _ _ _ qq171 qq176 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq178 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq100) rfl
                                                      have qq179 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq8 qq172) rfl
                                                      let qq180 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq172
                                                      have qq181 := Cash.Proof.mulL _ _ _ _ _ _ qq178 qq179 (@Cash.Proof.aj ℝ qq8 qq101 qq180)
                                                      have qq182 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq8 (⟨1, 0, 1⟩) rfl) qq181 (Cash.L.negD _ _ 4 qq177 (Cash.L.packD _ _ qq175))
                                                      have qq183 := @Cash.L.unpackD ℝ qq8 (Cash.Proof.node qq101 qq180) Cash.Proof.Kind.eq qq182
                                                      have qq184 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 504, 0⟩) (⟨0, 504, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq100) rfl
                                                      have qq185 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 504, 0⟩) (⟨252, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq172) rfl
                                                      let qq186 := Cash.Proof.leaf ⟨0, 504, 0⟩ qq100
                                                      have qq187 := @Cash.Proof.aj ℝ qq8 qq186 (Cash.Proof.leaf ⟨252, 0, 0⟩ qq172)
                                                      have qq188 := Cash.Proof.heqMul _ _ _ qq183 (Cash.Proof.mulL _ _ _ _ _ _ qq184 qq185 qq187)
                                                      let qq189 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq92 2 Cash.Proof.eps)
                                                      have qq190 := @Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq189
                                                      let qq191 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq92 4 Cash.Proof.eps)
                                                      have qq192 := @Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq191
                                                      have qq193 := Cash.Proof.preB qq92 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps)
                                                      have qq194 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq193 rfl
                                                      let qq195 := Cash.Proof.pre (Cash.L.Lg qq189) 1 Cash.Proof.eps
                                                      have qq196 := @Cash.Proof.aLeaf ℝ qq8 qq195 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have qq197 := @Cash.Proof.cLeaf ℝ qq8 qq195 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      let qq198 := Cash.Proof.pre (Cash.L.Lg qq191) 1 Cash.Proof.eps
                                                      let qq199 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq198
                                                      have qq200 := Cash.Proof.left1 _ _ _ _ _ qq197 (@Cash.Proof.azr ℝ qq8 qq199)
                                                      have qq201 := Cash.L.sqLinked _ _ _ _ _ _ qq190 qq192 qq194 qq196 qq200
                                                      have qq202 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2016, 0, 0⟩) (⟨2016, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq198) (@Eq.refl Bool true)
                                                      have qq203 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2016, 0, 0⟩) (⟨0, 4032, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq195) (@Eq.refl Bool true)
                                                      let qq204 := Cash.Proof.leaf ⟨0, 4032, 0⟩ qq195
                                                      have qq205 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.leaf ⟨2016, 0, 0⟩ qq198) qq204
                                                      have qq206 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq201)) (Cash.Proof.mulL _ _ _ _ _ _ qq202 qq203 qq205)
                                                      have qq207 := Cash.Proof.hadd _ _ _ _ _ qq188 qq206 (@Cash.Proof.right0 ℝ _ _ qq204 _ _ _ (@Cash.Proof.left1 ℝ _ qq186 _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ qq186 _))
                                                        (@Cash.Proof.aj ℝ _ _ qq204))
                                                      let qq211 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 2 Cash.Proof.eps)
                                                      let qq213 := Cash.Proof.pre qq7 1 Cash.Proof.eps
                                                      let qq214 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq213
                                                      have qq215 := @Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq214
                                                      let qq217 := Cash.Proof.pre qq4 64 Cash.Proof.eps
                                                      let qq218 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq217
                                                      let qq220 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 32 Cash.Proof.eps)
                                                      let qq232 := Cash.Proof.pre qq92 1 Cash.Proof.eps
                                                      let qq233 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq232
                                                      have qq234 := @Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq233
                                                      have qq235 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps) rfl
                                                      have qq236 := @Cash.Proof.aLeaf ℝ qq8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                                      have qq237 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps) rfl
                                                      have qq238 := @Cash.Proof.aLeaf ℝ qq8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                      have qq239 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps) rfl
                                                      have qq240 := @Cash.Proof.aLeaf ℝ qq8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have qq241 := Cash.L.assemble _ _ _ _ _ _ qq60 qq60 (@Cash.Proof.hpos ℝ qq8 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq8 (⟨2, 0, 0⟩) rfl) qq239 qq240
                                                      have qq242 := Cash.L.assemble _ _ _ _ _ _ qq241 qq60 (@Cash.Proof.hpos ℝ qq8 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq8 (⟨2, 0, 0⟩) rfl) qq237 qq238
                                                      have qq243 := Cash.L.assemble _ _ _ _ _ _ qq242 qq242 (@Cash.Proof.hpos ℝ qq8 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq8 (⟨8, 0, 0⟩) rfl) qq235 qq236
                                                      have qq244 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps) rfl
                                                      have qq245 := Cash.L.assemble _ _ _ _ _ _ qq243 qq74 (@Cash.Proof.hpos ℝ qq8 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq8 (⟨15625, 0, 0⟩) rfl) qq244 (@Cash.Proof.ajs ℝ _ _ _)
                                                      have qq246 := @Cash.Proof.cLeaf ℝ qq8 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                                      have qq247 := Cash.Proof.left0 _ _ _ _ _ qq246 (@Cash.Proof.azl ℝ qq8 qq233)
                                                      have qq248 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps) rfl
                                                      have qq249 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq8 (⟨1, 0, 0⟩) rfl)
                                                      have qq250 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq8 (⟨1000000, 0, 0⟩) rfl) qq248 qq249
                                                      have qq251 := @Cash.Proof.cLeaf ℝ qq8 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                                      have qq252 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq8 1000000) qq251
                                                      have qq253 := @Cash.Proof.ajs ℝ qq8 qq233 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps)
                                                      have qq254 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq8 qq92) qq252 qq253
                                                      have qq255 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq254 (And.left (Dial.pay qq2))
                                                      have qq256 := @Cash.Proof.cLeaf ℝ qq8 qq232 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq257 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq233 (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                        ⟨0, 1, 0⟩ qq232) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq246 qq256 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq258 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps) rfl
                                                      have qq259 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR ℝ qq8 qq232) (@Eq.refl Bool true)
                                                      have qq260 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ qq232)
                                                      have qq261 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq8 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq258 qq259 qq260) (Cash.L.negD _ _ 5 qq257 (Cash.L.packD _ _ qq255))
                                                      have qq262 := @Cash.Proof.cLeaf ℝ qq8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq263 := @Cash.Proof.cLeaf ℝ qq8 qq232 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                                      have qq264 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ qq232) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                        ⟨1, 0, 999999⟩ qq232) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq262 qq263 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq265 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps) rfl
                                                      have qq266 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq232) rfl
                                                      have qq267 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq233
                                                      have qq268 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 999999⟩ qq232) (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                        ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq233 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq233) qq265 qq266 qq267
                                                      have qq269 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ qq8 (⟨1000000, 0, 0⟩) rfl) qq268 (Cash.L.negD _ _ _ qq264 qq261)
                                                      have qq270 := @Cash.Proof.cLeaf ℝ qq8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                                      have qq271 := @Cash.Proof.cLeaf ℝ qq8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq272 := Cash.Proof.both _ _ _ _ _ _ _ qq271 qq270 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      let qq273 := Cash.Proof.pre (Cash.L.Lg qq233) 1 Cash.Proof.eps
                                                      have qq274 := @Cash.Proof.cLeaf ℝ qq8 qq273 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have qq275 := Cash.Proof.both _ _ _ _ _ _ _ qq272 qq274 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      let qq276 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                        ⟨6, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq273)
                                                      have qq277 := Cash.L.negD _ _ _ qq275 (@Cash.L.topD ℝ qq8 qq276)
                                                      have qq278 := @Cash.Proof.cLeaf ℝ qq8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                                      have qq279 := @Cash.Proof.cLeaf ℝ qq8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have qq280 := Cash.Proof.both _ _ _ _ _ _ _ qq279 qq278 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      let qq281 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq273
                                                      have qq282 := Cash.Proof.left0 _ _ _ _ _ qq280 (@Cash.Proof.azl ℝ qq8 qq281)
                                                      have qq284 := fun (qq231 : Cash.L.D qq233 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq234 qq245 qq247 qq282 _ _ _ 7 qq231 qq250 qq269 qq277 (@Eq.refl Bool true)
                                                      have qq285 := Cash.Proof.preB qq92 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps)
                                                      have qq286 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq285 rfl
                                                      have qq288 := fun (qq230 : Cash.L.D qq189 6) => Cash.L.Product.conflict _ _ _ qq286 _ _ _ (Cash.L.refute _ _ qq284) (Cash.L.refute _ _ qq284) qq230 (@Eq.refl Bool true)
                                                      have qq290 := fun (qq229 : Cash.L.D qq191 6) => Cash.L.Product.conflict _ _ _ qq194 _ _ _ (Cash.L.refute _ _ qq288) (Cash.L.refute _ _ qq288) qq229 rfl
                                                      have qq291 := Cash.Proof.preB qq92 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps)
                                                      have qq292 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq291 rfl
                                                      have qq294 := fun (qq228 : Cash.L.D qq93 6) => Cash.L.Product.conflict _ _ _ qq292 _ _ _ (Cash.L.refute _ _ qq290) (Cash.L.refute _ _ qq290) qq228 (@Eq.refl Bool true)
                                                      have qq296 := fun (qq227 : Cash.L.D qq94 6) => Cash.L.Product.conflict _ _ _ qq96 _ _ _ (Cash.L.refute _ _ qq294) (Cash.L.refute _ _ qq294) qq227 rfl
                                                      have qq298 := fun (qq226 : Cash.L.D qq167 6) => Cash.L.Product.conflict _ _ _ qq170 _ _ _ (Cash.L.refute _ _ qq296) (Cash.L.refute _ _ qq296) qq226 rfl
                                                      have qq299 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq8 qq92)
                                                      have qq300 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq299 qq286) qq194
                                                      have qq301 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq300 qq292) qq96
                                                      have qq302 := @Cash.Proof.cLeaf ℝ qq8 qq166 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq303 := @Cash.Proof.normNeg ℝ _ (qq92 ^ 32 :) qq167 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq166) (Cash.Proof.powDouble _ _ _ _ qq301 qq170) qq302
                                                      have qq304 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq8 qq4) qq303 (@Cash.Proof.ajs ℝ _ qq126 _)
                                                      have qq305 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq304 (And.left (And.right (Dial.pay qq2)))
                                                      have qq306 := @Cash.Proof.cLeaf ℝ qq8 qq166 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have qq307 := @Cash.Proof.cLeaf ℝ qq8 qq125 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq308 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq166) qq126 qq167 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq125) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq306 qq307
                                                        (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq309 := @Cash.Proof.cLeaf ℝ qq8 qq125 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have qq310 := @Cash.Proof.left1 ℝ _ qq167 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq125) qq126 Cash.Proof.z qq167 qq309 (@Cash.Proof.azr ℝ qq8 qq167)
                                                      have qq311 := @Cash.Proof.cLeaf ℝ qq8 qq128 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      let qq312 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq128
                                                      let qq313 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq128
                                                      have qq314 := @Cash.Proof.left1 ℝ _ qq173 qq312 qq313 Cash.Proof.z qq173 qq311 (@Cash.Proof.azr ℝ qq8 qq173)
                                                      let qq315 := Cash.Proof.node qq173 qq312
                                                      have qq317 := fun (qq225 : Cash.L.D qq126 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq168 qq127 qq310 qq314 _ _ 6 _ (Cash.L.refute _ _ qq298) qq225 (Cash.L.negD _ _ 5 qq308
                                                        (Cash.L.packD _ _ qq305)) (@Cash.L.topD ℝ qq8 qq315) (@Eq.refl Bool true)
                                                      have qq319 := fun (qq224 : Cash.L.D qq111 6) => Cash.L.Product.conflict _ _ _ qq33 _ _ _ (Cash.L.refute _ _ qq317) (Cash.L.refute _ _ qq317) qq224 rfl
                                                      have qq321 := fun (qq223 : Cash.L.D qq26 6) => Cash.L.Product.conflict _ _ _ qq35 _ _ _ (Cash.L.refute _ _ qq319) (Cash.L.refute _ _ qq319) qq223 rfl
                                                      have qq323 := fun (qq222 : Cash.L.D qq14 6) => Cash.L.Product.conflict _ _ _ qq10 _ _ _ (Cash.L.refute _ _ qq321) (Cash.L.refute _ _ qq321) qq222 rfl
                                                      have qq325 := fun (qq221 : Cash.L.D qq148 6) => Cash.L.Product.conflict _ _ _ qq151 _ _ _ (Cash.L.refute _ _ qq323) (Cash.L.refute _ _ qq323) qq221 rfl
                                                      have qq326 := Cash.Proof.preB qq4 _ _ _ 16 16 (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps)
                                                      have qq327 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq326 rfl
                                                      have qq329 := fun (qq219 : Cash.L.D qq220 6) => Cash.L.Product.conflict _ _ _ qq327 _ _ _ (Cash.L.refute _ _ qq325) (Cash.L.refute _ _ qq325) qq219 (@Eq.refl Bool true)
                                                      have qq330 := Cash.Proof.preB qq4 _ _ _ 32 32 (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps)
                                                      have qq331 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq330 rfl
                                                      have qq333 := fun (qq216 : Cash.L.D qq218 6) => Cash.L.Product.conflict _ _ _ qq331 _ _ _ (Cash.L.refute _ _ qq329) (Cash.L.refute _ _ qq329) qq216 (@Eq.refl Bool true)
                                                      have qq334 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq36 qq10) qq151
                                                      have qq335 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq334 qq327) qq331
                                                      have qq336 := @Cash.Proof.cLeaf ℝ qq8 qq217 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq337 := @Cash.Proof.normNeg ℝ _ (qq4 ^ 64 :) qq218 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq217) qq335 qq336
                                                      have qq338 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq8 qq7) qq337 (@Cash.Proof.ajs ℝ _ qq214 _)
                                                      have qq339 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq338 (And.left (And.right (And.right (Dial.pay qq2))))
                                                      have qq340 := @Cash.Proof.cLeaf ℝ qq8 qq217 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have qq341 := @Cash.Proof.cLeaf ℝ qq8 qq213 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq342 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq217) qq214 qq218 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq213) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq340 qq341
                                                        (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq343 := @Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq218
                                                      have qq344 := @Cash.Proof.cLeaf ℝ qq8 qq213 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have qq345 := @Cash.Proof.left1 ℝ _ qq218 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq213) qq214 Cash.Proof.z qq218 qq344 (@Cash.Proof.azr ℝ qq8 qq218)
                                                      let qq346 := Cash.Proof.pre (Cash.L.Lg qq214) 1 Cash.Proof.eps
                                                      have qq347 := @Cash.Proof.cLeaf ℝ qq8 qq346 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      let qq348 := Cash.Proof.pre (Cash.L.Lg qq218) 1 Cash.Proof.eps
                                                      let qq349 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq348
                                                      have qq350 := Cash.Proof.left1 _ _ _ _ _ qq347 (@Cash.Proof.azr ℝ qq8 qq349)
                                                      let qq351 := Cash.Proof.node qq349 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq346)
                                                      have qq353 := fun (qq212 : Cash.L.D qq214 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq343 qq215 qq345 qq350 _ _ 6 _ (Cash.L.refute _ _ qq333) qq212 (Cash.L.negD _ _ 5 qq342
                                                        (Cash.L.packD _ _ qq339)) (@Cash.L.topD ℝ qq8 qq351) (@Eq.refl Bool true)
                                                      have qq355 := fun (qq210 : Cash.L.D qq211 6) => Cash.L.Product.conflict _ _ _ qq40 _ _ _ (Cash.L.refute _ _ qq353) (Cash.L.refute _ _ qq353) qq210 rfl
                                                      have qq357 := fun (qq209 : Cash.L.D qq46 6) => Cash.L.Product.conflict _ _ _ qq30 _ _ _ (Cash.L.refute _ _ qq355) (Cash.L.refute _ _ qq355) qq209 rfl
                                                      have qq363 := @Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq220
                                                      let qq364 := Cash.Proof.pre (Cash.L.Lg qq220) 1 Cash.Proof.eps
                                                      have qq365 := @Cash.Proof.aLeaf ℝ qq8 qq364 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have qq366 := @Cash.Proof.cLeaf ℝ qq8 qq364 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have qq367 := @Cash.Proof.left1 ℝ _ qq349 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq364) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq364) Cash.Proof.z qq349 qq366 (@Cash.Proof.azr ℝ qq8 qq349)
                                                      have qq368 := Cash.L.sqLinked _ _ _ _ _ _ qq363 qq343 qq331 qq365 qq367
                                                      have qq369 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq348) rfl
                                                      have qq370 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq364) (@Eq.refl Bool true)
                                                      let qq371 := Cash.Proof.leaf ⟨0, 8, 0⟩ qq364
                                                      have qq372 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.leaf ⟨4, 0, 0⟩ qq348) qq371
                                                      have qq373 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq368)) (Cash.Proof.mulL _ _ _ _ _ _ qq369 qq370 qq372)
                                                      have qq374 := @Cash.Proof.aLeaf ℝ qq8 qq198 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have qq375 := @Cash.Proof.cLeaf ℝ qq8 qq198 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have qq376 := @Cash.Proof.azl ℝ qq8 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq97)
                                                      have qq377 := Cash.L.sqLinked _ _ _ _ _ _ qq192 (@Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq93) qq292 qq374 (Cash.Proof.left0 _ _ _ _ _ qq375 qq376)
                                                      have qq378 := @Cash.Proof.cLeaf ℝ qq8 qq97 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq379 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq198) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq97) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq198) (Cash.Proof.leaf
                                                        ⟨0, 1, 0⟩ qq97) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq375 qq378 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq380 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq198) rfl
                                                      have qq381 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq8 qq97) rfl
                                                      let qq382 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq97
                                                      have qq383 := Cash.Proof.mulL _ _ _ _ _ _ qq380 qq381 (@Cash.Proof.aj ℝ qq8 qq199 qq382)
                                                      have qq384 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq8 (⟨1, 0, 1⟩) rfl) qq383 (Cash.L.negD _ _ 4 qq379 (Cash.L.packD _ _ qq377))
                                                      have qq385 := @Cash.L.unpackD ℝ qq8 (Cash.Proof.node qq199 qq382) Cash.Proof.Kind.eq qq384
                                                      have qq386 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2016, 0⟩) (⟨0, 2016, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq198) rfl
                                                      have qq387 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2016, 0⟩) (⟨1008, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq97) rfl
                                                      let qq388 := Cash.Proof.leaf ⟨0, 2016, 0⟩ qq198
                                                      let qq389 := Cash.Proof.leaf ⟨1008, 0, 0⟩ qq97
                                                      have qq390 := Cash.Proof.mulL _ _ _ _ _ _ qq386 qq387 (@Cash.Proof.aj ℝ qq8 qq388 qq389)
                                                      have qq393 := fun (qq391 : Cash.L.D qq351 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq343 qq215 qq345 qq350 _ _ 6 _ (Cash.L.refute _ _ qq333) (@Cash.L.topD ℝ qq8 qq214)
                                                        (Cash.L.negD _ _ 5 qq342 (Cash.L.packD _ _ qq339)) qq391 rfl
                                                      have qq394 := @Cash.Proof.cLeaf ℝ qq8 qq348 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq395 := Cash.Proof.both _ _ _ _ _ _ _ qq394 qq347 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq396 := Cash.L.negD _ _ _ qq395 (Cash.L.refute _ _ qq393)
                                                      let qq397 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq346
                                                      have qq398 := @Cash.L.unpackD ℝ qq8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq348) qq397) Cash.Proof.Kind.ge qq396
                                                      have qq399 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq348) rfl
                                                      have qq400 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq346) rfl
                                                      have qq401 := Cash.Proof.mulL _ _ _ _ _ _ qq399 qq400 (@Cash.Proof.aj ℝ _ _ _)
                                                      have qq402 := Cash.Proof.hmul _ _ _ _ _ qq398 (@Cash.Proof.hpos ℝ qq8 (⟨4, 0, 0⟩) rfl) qq401
                                                      have qq403 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ qq385 qq390) qq402 (@Cash.Proof.left1 ℝ _ qq388 qq389 _ _ _ (@Cash.Proof.right1 ℝ _ _ _ qq389 _ _
                                                        (@Cash.Proof.aj ℝ _ qq389 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ qq388 _))
                                                      have qq404 := @Cash.Proof.cLeaf ℝ qq8 qq348 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                      let qq405 := Cash.Proof.leaf ⟨4, 0, 0⟩ qq346
                                                      let qq406 := Cash.Proof.node qq389 qq405
                                                      have qq407 := Cash.Proof.right0 _ _ _ _ _ qq404 (@Cash.Proof.azl ℝ qq8 qq406)
                                                      have qq408 := Cash.Proof.right1 _ _ _ _ _ qq407 (@Cash.Proof.aj ℝ qq8 qq388 qq406)
                                                      have qq409 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.node qq388 qq406) qq371
                                                      have qq410 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq373 qq403 (Cash.Proof.left0 _ _ _ _ _ qq408 qq409)
                                                      have qq413 := fun (qq411 : Cash.L.D qq315 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq168 qq127 qq310 qq314 _ _ 6 _ (Cash.L.refute _ _ qq298) (@Cash.L.topD ℝ qq8 qq126)
                                                        (Cash.L.negD _ _ 5 qq308 (Cash.L.packD _ _ qq305)) qq411 rfl
                                                      have qq414 := Cash.L.negD _ _ _ (@Cash.Proof.both ℝ _ qq173 qq312 _ qq313 _ _ _ qq176 qq311 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)) (Cash.L.refute _ _ qq413)
                                                      have qq415 := @Cash.L.unpackD ℝ qq8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq172) qq313) Cash.Proof.Kind.ge qq414
                                                      have qq416 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨252, 0, 0⟩) (⟨0, 252, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq172) rfl
                                                      have qq417 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨252, 0, 0⟩) (⟨252, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq128) rfl
                                                      have qq418 := Cash.Proof.mulL _ _ _ _ _ _ qq416 qq417 (@Cash.Proof.aj ℝ _ _ _)
                                                      have qq419 := Cash.Proof.hmul _ _ _ _ _ qq415 (@Cash.Proof.hpos ℝ qq8 (⟨252, 0, 0⟩) rfl) qq418
                                                      have qq420 := @Cash.Proof.hpos ℝ qq8 (⟨50000000, 0, 34657358⟩) rfl
                                                      have qq421 := @Cash.Proof.cLeaf ℝ qq8 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                      have qq422 := @Cash.Proof.azl ℝ qq8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      have qq423 := Cash.L.log2Lower _ _ qq60 (Cash.Proof.left0 _ _ _ _ _ qq421 qq422)
                                                      have qq424 := @Cash.Proof.cLeaf ℝ qq8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq425 := Cash.Proof.both _ _ _ _ _ _ _ qq421 qq424 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq426 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps) rfl
                                                      have qq427 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) qq65 rfl
                                                      have qq428 := Cash.Proof.mulL _ _ _ _ _ _ qq426 qq427 (@Cash.Proof.aj ℝ _ _ _)
                                                      have qq429 := Cash.L.posScaleD _ _ _ 2 qq420 qq428 (Cash.L.negD _ _ 1 qq425 (Cash.L.packD _ _ qq423))
                                                      have qq430 := @Cash.Proof.cLeaf ℝ qq8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                                      have qq431 := Cash.Proof.both _ _ _ _ _ _ _ qq262 qq430 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq432 := @Cash.L.unpackD ℝ qq8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                        ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ qq431 qq429)
                                                      have qq433 := @Cash.Proof.hpos ℝ qq8 (⟨7695015438898740217452, 0, 996484374⟩) rfl
                                                      have qq434 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨7695015438898740217452, 0, 996484374⟩) (⟨0, 7695015438898740217452, 996484374⟩) (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps) rfl
                                                      have qq435 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨7695015438898740217452, 0, 996484374⟩) (⟨28419995192912384, 0, 2550⟩) qq65 rfl
                                                      have qq436 := Cash.Proof.mulL _ _ _ _ _ _ qq434 qq435 (@Cash.Proof.aj ℝ _ _ _)
                                                      have qq437 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq419 (Cash.Proof.hmul _ _ _ _ _ qq432 qq433 qq436) (@Cash.Proof.right1 ℝ _ _ _ _ _ _
                                                        (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                      let qq438 := Cash.Proof.leaf ⟨0, 252, 0⟩ qq172
                                                      let qq439 := Cash.Proof.node (Cash.Proof.leaf ⟨252, 0, 0⟩ qq128) (Cash.Proof.leaf ⟨28419995192912384, 0, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                        ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      let qq440 := Cash.Proof.node qq438 qq388
                                                      let qq441 := Cash.Proof.node qq406 qq439
                                                      have qq442 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq8 qq388 qq438) (@Cash.Proof.aj ℝ qq8 qq406 qq439) (@Cash.Proof.aj ℝ qq8 qq440 qq441)
                                                      let qq443 := Cash.Proof.node qq440 qq441
                                                      have qq444 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.leaf ⟨0, 7695015438898740217452, 996484374⟩ Cash.Proof.eps) qq443
                                                      have qq445 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 7695015438898740217452, 996484374⟩ Cash.Proof.eps) qq443) qq371
                                                      have qq446 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq442 qq444) qq445
                                                      have qq447 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq410 qq437 qq446
                                                      have qq448 := @Cash.Proof.ajs ℝ qq8 qq186 (Cash.Proof.leaf ⟨0, 7695015438898740217452, 996484374⟩ Cash.Proof.eps)
                                                      have qq449 := @Cash.Proof.cLeaf ℝ qq8 qq172 (⟨252, 0, 0⟩) (⟨0, 252, 0⟩) rfl
                                                      have qq450 := @Cash.Proof.cLeaf ℝ qq8 qq198 (⟨2016, 0, 0⟩) (⟨0, 2016, 0⟩) rfl
                                                      have qq451 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨252, 0, 0⟩ qq172) (Cash.Proof.leaf ⟨2016, 0, 0⟩ qq198) qq438 qq388 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq449 qq450
                                                        (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq452 := Cash.Proof.left0 _ _ _ _ _ qq451 (@Cash.Proof.azl ℝ qq8 qq53)
                                                      have qq453 := Cash.Proof.left1 _ _ _ _ _ qq452 (@Cash.Proof.aj ℝ qq8 qq161 qq53)
                                                      let qq454 := Cash.Proof.node qq161 qq53
                                                      have qq455 := Cash.Proof.right0 _ _ _ _ _ qq453 (@Cash.Proof.aj ℝ qq8 qq454 qq441)
                                                      let qq456 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 7695015438898740217452, 996484374⟩ Cash.Proof.eps) qq186
                                                      let qq457 := Cash.Proof.node qq454 qq441
                                                      have qq458 := Cash.Proof.both _ _ _ _ _ _ _ qq448 qq455 (@Cash.Proof.aj ℝ qq8 qq456 qq457)
                                                      let qq459 := Cash.Proof.node qq371 qq204
                                                      let qq460 := Cash.Proof.node qq55 qq162
                                                      have qq461 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq8 qq204 qq371) (@Cash.Proof.aj ℝ qq8 qq459 qq460)
                                                      let qq462 := Cash.Proof.node qq459 qq460
                                                      have qq463 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.node qq456 qq457) qq462
                                                      have qq465 := @Cash.Proof.aLeaf ℝ qq8 Cash.Proof.eps (⟨7695015438897743733077, 0, 996484374⟩) (⟨0, 7695015438898740217452, 996484374⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq466 := @Cash.Proof.cLeaf ℝ qq8 qq100 (⟨504, 0, 0⟩) (⟨0, 504, 0⟩) rfl
                                                      have qq467 := @Cash.Proof.azr ℝ qq8 (Cash.Proof.leaf ⟨8064, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      have qq468 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.leaf ⟨8064, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq122
                                                      have qq469 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq466 qq467) qq468
                                                      let qq470 := Cash.Proof.node (Cash.Proof.leaf ⟨8064, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq122
                                                      have qq471 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq470
                                                      have qq472 := @Cash.Proof.cLeaf ℝ qq8 qq97 (⟨0, 1008, 0⟩) (⟨1008, 0, 0⟩) rfl
                                                      have qq473 := @Cash.Proof.right0 ℝ _ qq389 qq405 qq107 Cash.Proof.z qq405 qq472 (@Cash.Proof.azl ℝ qq8 qq405)
                                                      have qq474 := @Cash.Proof.cLeaf ℝ qq8 qq128 (⟨0, 252, 0⟩) (⟨252, 0, 0⟩) rfl
                                                      have qq475 := @Cash.Proof.aLeaf ℝ qq8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 28419995069484800, 2550⟩)
                                                        (⟨28419995192912384, 0, 2550⟩) (⟨48384, 0, 0⟩) rfl
                                                      have qq476 := Cash.Proof.both _ _ _ _ _ _ _ qq474 qq475 (@Cash.Proof.azl ℝ _ _)
                                                      have qq477 := @Cash.Proof.aj ℝ qq8 qq405 (Cash.Proof.leaf ⟨48384, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      let qq478 := Cash.Proof.node qq405 (Cash.Proof.leaf ⟨48384, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      have qq479 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ qq473 qq476 qq477) (@Cash.Proof.aj ℝ qq8 qq454 qq478)
                                                      have qq480 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ qq465 qq469 qq471) qq479 (@Cash.Proof.aj ℝ _ _ _)
                                                      have qq481 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq470) (Cash.Proof.node qq454 qq478)) qq462
                                                      have qq485 := fun (qq483 : Cash.L.D qq276 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq234 qq245 qq247 qq282 _ _ _ 2 (@Cash.L.topD ℝ qq8 qq233) qq250 qq269
                                                        (@Cash.L.negD ℝ _ qq276 _ 1 qq275 qq483) rfl
                                                      have qq486 := Cash.L.negD _ _ _ qq275 (Cash.L.refute _ _ qq485)
                                                      have qq487 := @Cash.L.unpackD ℝ qq8 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                        ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                        ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) qq281) Cash.Proof.Kind.ge qq486
                                                      have qq488 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8064, 0, 0⟩) (⟨8064, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq273) rfl
                                                      have qq489 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨8064, 0, 0⟩) (⟨0, 48384, 0⟩) qq65 rfl
                                                      have qq490 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8064, 0, 0⟩) (⟨0, 8064, 0⟩) qq83 rfl
                                                      have qq491 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.leaf ⟨0, 8064, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                        ⟨0, 48384, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      have qq492 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8064, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                        (Cash.Proof.leaf ⟨0, 48384, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨8064, 0, 0⟩ qq273)
                                                      have qq493 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq490 qq489 qq491) qq488 qq492
                                                      have qq494 := Cash.Proof.hmul _ _ _ _ _ qq487 (@Cash.Proof.hpos ℝ qq8 (⟨8064, 0, 0⟩) rfl) qq493
                                                      have qq495 := @Cash.Proof.aLeaf ℝ qq8 qq155 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have qq496 := @Cash.Proof.cLeaf ℝ qq8 qq155 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have qq497 := @Cash.Proof.azl ℝ qq8 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq364)
                                                      have qq498 := Cash.L.sqLinked _ _ _ _ _ _ qq149 qq363 qq327 qq495 (Cash.Proof.left0 _ _ _ _ _ qq496 qq497)
                                                      have qq499 := @Cash.Proof.cLeaf ℝ qq8 qq364 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq500 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq155) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq364) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq155) (Cash.Proof.leaf
                                                        ⟨0, 1, 0⟩ qq364) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq496 qq499 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq501 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq155) rfl
                                                      have qq502 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq8 qq364) rfl
                                                      let qq503 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq364
                                                      have qq504 := Cash.Proof.mulL _ _ _ _ _ _ qq501 qq502 (@Cash.Proof.aj ℝ qq8 qq156 qq503)
                                                      have qq505 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq8 (⟨1, 0, 1⟩) rfl) qq504 (Cash.L.negD _ _ 4 qq500 (Cash.L.packD _ _ qq498))
                                                      have qq506 := @Cash.L.unpackD ℝ qq8 (Cash.Proof.node qq156 qq503) Cash.Proof.Kind.eq qq505
                                                      have qq507 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq155) rfl
                                                      have qq508 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq364) rfl
                                                      let qq509 := Cash.Proof.leaf ⟨0, 16, 0⟩ qq155
                                                      let qq510 := Cash.Proof.leaf ⟨8, 0, 0⟩ qq364
                                                      have qq511 := Cash.Proof.mulL _ _ _ _ _ _ qq507 qq508 (@Cash.Proof.aj ℝ qq8 qq509 qq510)
                                                      have qq512 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq494 (Cash.Proof.heqMul _ _ _ qq506 qq511) (@Cash.Proof.both ℝ _ _ _ qq509 qq510 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ qq509 _ _
                                                        (@Cash.Proof.ajs ℝ _ _ qq509) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ qq510) (@Cash.Proof.aj ℝ _ _ _))
                                                      have qq513 := @Cash.Proof.aLeaf ℝ qq8 qq273 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have qq514 := @Cash.Proof.cLeaf ℝ qq8 qq273 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have qq515 := @Cash.Proof.azl ℝ qq8 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq195)
                                                      have qq516 := Cash.L.sqLinked _ _ _ _ _ _ qq234 qq190 qq286 qq513 (Cash.Proof.left0 _ _ _ _ _ qq514 qq515)
                                                      have qq517 := @Cash.Proof.cLeaf ℝ qq8 qq195 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq518 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq273) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq195) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq273) (Cash.Proof.leaf
                                                        ⟨0, 1, 0⟩ qq195) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq514 qq517 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq519 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq273) rfl
                                                      have qq520 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq8 qq195) rfl
                                                      let qq521 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq195
                                                      have qq522 := Cash.Proof.mulL _ _ _ _ _ _ qq519 qq520 (@Cash.Proof.aj ℝ qq8 qq281 qq521)
                                                      have qq523 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq8 (⟨1, 0, 1⟩) rfl) qq522 (Cash.L.negD _ _ 4 qq518 (Cash.L.packD _ _ qq516))
                                                      have qq524 := @Cash.L.unpackD ℝ qq8 (Cash.Proof.node qq281 qq521) Cash.Proof.Kind.eq qq523
                                                      have qq525 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8064, 0⟩) (⟨0, 8064, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq273) rfl
                                                      have qq526 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8064, 0⟩) (⟨4032, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq195) rfl
                                                      let qq527 := Cash.Proof.leaf ⟨4032, 0, 0⟩ qq195
                                                      have qq528 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.leaf ⟨0, 8064, 0⟩ qq273) qq527
                                                      have qq529 := Cash.Proof.heqMul _ _ _ qq524 (Cash.Proof.mulL _ _ _ _ _ _ qq525 qq526 qq528)
                                                      have qq530 := @Cash.Proof.cLeaf ℝ qq8 qq273 (⟨8064, 0, 0⟩) (⟨0, 8064, 0⟩) rfl
                                                      have qq531 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨8064, 0, 0⟩ qq273) qq510 (Cash.Proof.leaf ⟨0, 8064, 0⟩ qq273) Cash.Proof.z qq510 qq530 (@Cash.Proof.azl ℝ qq8 qq510)
                                                      have qq532 := Cash.Proof.right0 _ _ _ _ _ qq531 (@Cash.Proof.aj ℝ qq8 qq510 qq527)
                                                      let qq533 := Cash.Proof.node qq510 qq527
                                                      have qq534 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8064, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                        (Cash.Proof.node qq509 (Cash.Proof.leaf ⟨0, 48384, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) qq533
                                                      have qq535 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq512 qq529 (Cash.Proof.left1 _ _ _ _ _ qq532 qq534)
                                                      have qq536 := @Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq211
                                                      have qq537 := @Cash.Proof.aLeaf ℝ qq8 qq346 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have qq538 := @Cash.Proof.cLeaf ℝ qq8 qq346 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      let qq539 := Cash.Proof.pre (Cash.L.Lg qq211) 1 Cash.Proof.eps
                                                      let qq540 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq539
                                                      have qq541 := Cash.Proof.left0 _ _ _ _ _ qq538 (@Cash.Proof.azl ℝ qq8 qq540)
                                                      have qq542 := Cash.L.sqLinked _ _ _ _ _ _ qq215 qq536 qq40 qq537 qq541
                                                      have qq543 := @Cash.Proof.cLeaf ℝ qq8 qq539 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq544 := Cash.Proof.both _ _ _ _ _ _ _ qq538 qq543 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq545 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq346) rfl
                                                      have qq546 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq8 qq539) rfl
                                                      have qq547 := Cash.Proof.mulL _ _ _ _ _ _ qq545 qq546 (@Cash.Proof.aj ℝ _ qq397 _)
                                                      have qq548 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq8 (⟨1, 0, 1⟩) rfl) qq547 (Cash.L.negD _ _ 4 qq544 (Cash.L.packD _ _ qq542))
                                                      have qq549 := @Cash.L.unpackD ℝ qq8 (Cash.Proof.node qq397 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq539)) Cash.Proof.Kind.eq qq548
                                                      have qq550 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq346) rfl
                                                      have qq551 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq539) rfl
                                                      have qq552 := Cash.Proof.mulL _ _ _ _ _ _ qq550 qq551 (@Cash.Proof.aj ℝ _ _ _)
                                                      have qq553 := @Cash.Proof.aLeaf ℝ qq8 qq539 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have qq554 := @Cash.Proof.cLeaf ℝ qq8 qq539 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      let qq555 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq50
                                                      have qq556 := Cash.Proof.left0 _ _ _ _ _ qq554 (@Cash.Proof.azl ℝ qq8 qq555)
                                                      have qq557 := Cash.L.sqLinked _ _ _ _ _ _ qq536 (@Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq46) qq30 qq553 qq556
                                                      have qq558 := @Cash.Proof.cLeaf ℝ qq8 qq50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq559 := Cash.Proof.both _ _ _ _ _ _ _ qq554 qq558 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq560 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq539) rfl
                                                      have qq561 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq8 qq50) rfl
                                                      have qq562 := Cash.Proof.mulL _ _ _ _ _ _ qq560 qq561 (@Cash.Proof.aj ℝ _ qq540 _)
                                                      have qq563 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq8 (⟨1, 0, 1⟩) rfl) qq562 (Cash.L.negD _ _ 4 qq559 (Cash.L.packD _ _ qq557))
                                                      have qq564 := @Cash.L.unpackD ℝ qq8 (Cash.Proof.node qq540 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq50)) Cash.Proof.Kind.eq qq563
                                                      have qq565 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq539) rfl
                                                      have qq566 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq50) rfl
                                                      have qq567 := Cash.Proof.mulL _ _ _ _ _ _ qq565 qq566 (@Cash.Proof.aj ℝ _ _ qq555)
                                                      have qq568 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq549 qq552) (Cash.Proof.heqMul _ _ _ qq564 qq567) (@Cash.Proof.left1 ℝ _ _ _ _ qq555 _
                                                        (@Cash.Proof.right0 ℝ _ _ qq555 _ _ qq555 (@Cash.Proof.cLeaf ℝ _ qq539 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq8 qq555)) (@Cash.Proof.aj ℝ _ _ qq555))
                                                      have qq569 := @Cash.Proof.aLeaf ℝ qq8 qq116 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have qq570 := @Cash.Proof.cLeaf ℝ qq8 qq116 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      let qq571 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq152
                                                      have qq572 := Cash.Proof.left0 _ _ _ _ _ qq570 (@Cash.Proof.azl ℝ qq8 qq571)
                                                      have qq573 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq26) (@Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq14) qq10 qq569 qq572
                                                      have qq574 := @Cash.Proof.cLeaf ℝ qq8 qq152 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq575 := Cash.Proof.both _ _ _ _ _ _ _ qq570 qq574 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq576 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq116) rfl
                                                      have qq577 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq8 qq152) rfl
                                                      let qq578 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq152
                                                      have qq579 := Cash.Proof.mulL _ _ _ _ _ _ qq576 qq577 (@Cash.Proof.aj ℝ qq8 qq117 qq578)
                                                      have qq580 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq8 (⟨1, 0, 1⟩) rfl) qq579 (Cash.L.negD _ _ 4 qq575 (Cash.L.packD _ _ qq573))
                                                      have qq581 := @Cash.L.unpackD ℝ qq8 (Cash.Proof.node qq117 qq578) Cash.Proof.Kind.eq qq580
                                                      have qq582 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq116) rfl
                                                      have qq583 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 64, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq152) rfl
                                                      let qq584 := Cash.Proof.leaf ⟨0, 64, 0⟩ qq116
                                                      let qq585 := Cash.Proof.leaf ⟨32, 0, 0⟩ qq152
                                                      have qq586 := Cash.Proof.mulL _ _ _ _ _ _ qq582 qq583 (@Cash.Proof.aj ℝ qq8 qq584 qq585)
                                                      have qq587 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq568 (Cash.Proof.heqMul _ _ _ qq581 qq586) (@Cash.Proof.both ℝ _ _ qq555 qq584 qq585 _ _ _ (@Cash.Proof.ajs ℝ _ _ qq584)
                                                        (@Cash.Proof.aj ℝ _ qq555 qq585) (@Cash.Proof.aj ℝ _ _ _))
                                                      have qq588 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.leaf ⟨0, 8064, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq584
                                                      let qq589 := Cash.Proof.leaf ⟨0, 4, 0⟩ qq346
                                                      have qq590 := @Cash.Proof.ajs ℝ qq8 (Cash.Proof.leaf ⟨0, 48384, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq589
                                                      let qq591 := Cash.Proof.node qq589 (Cash.Proof.leaf ⟨0, 48384, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      have qq592 := Cash.Proof.left1 _ _ _ _ _ qq590 (@Cash.Proof.aj ℝ qq8 qq509 qq591)
                                                      let qq593 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 8064, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq584
                                                      let qq594 := Cash.Proof.node qq509 qq591
                                                      have qq595 := Cash.Proof.both _ _ _ _ _ _ _ qq588 qq592 (@Cash.Proof.aj ℝ qq8 qq593 qq594)
                                                      let qq596 := Cash.Proof.node qq555 qq585
                                                      have qq597 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.node qq593 qq594) (Cash.Proof.node qq533 qq596)
                                                      have qq598 := Cash.Proof.both _ _ _ _ _ _ _ qq595 (@Cash.Proof.aj ℝ qq8 qq533 qq596) qq597
                                                      have qq599 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq535 qq587 qq598
                                                      have qq600 := @Cash.Proof.cLeaf ℝ qq8 qq155 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                                      have qq601 := @Cash.Proof.left0 ℝ _ qq161 qq53 qq509 Cash.Proof.z qq53 qq600 (@Cash.Proof.azl ℝ qq8 qq53)
                                                      have qq602 := @Cash.Proof.cLeaf ℝ qq8 qq346 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                      have qq603 := @Cash.Proof.cLeaf ℝ qq8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨48384, 0, 0⟩) (⟨0, 48384, 0⟩) rfl
                                                      have qq604 := Cash.Proof.both _ _ _ _ _ _ _ qq602 qq603 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq605 := Cash.Proof.both _ _ _ _ _ _ _ qq601 qq604 (@Cash.Proof.azr ℝ qq8 qq53)
                                                      have qq606 := @Cash.Proof.aLeaf ℝ qq8 qq116 (⟨63, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq607 := @Cash.Proof.cLeaf ℝ qq8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨8064, 0, 0⟩) (⟨0, 8064, 0⟩) rfl
                                                      let qq608 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq116
                                                      have qq609 := Cash.Proof.both _ _ _ _ _ _ _ qq607 qq606 (@Cash.Proof.azl ℝ qq8 qq608)
                                                      have qq610 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq608
                                                      let qq611 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq608
                                                      have qq612 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq609 qq610) qq605 (@Cash.Proof.aj ℝ qq8 qq611 qq53)
                                                      have qq613 := @Cash.Proof.cLeaf ℝ qq8 qq364 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                                      have qq614 := @Cash.Proof.cLeaf ℝ qq8 qq195 (⟨0, 4032, 0⟩) (⟨4032, 0, 0⟩) rfl
                                                      have qq615 := @Cash.Proof.both ℝ _ qq371 qq204 qq510 qq527 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq613 qq614 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq616 := @Cash.Proof.cLeaf ℝ qq8 qq152 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                                      have qq617 := Cash.Proof.both _ _ _ _ _ _ _ qq51 qq616 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq618 := @Cash.Proof.both ℝ _ qq459 qq460 qq533 qq596 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq615 qq617 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq619 := @Cash.Proof.azr ℝ qq8 (Cash.Proof.node qq611 qq53)
                                                      have qq621 := @Cash.Proof.cLeaf ℝ qq8 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have qq622 := @Cash.Proof.cLeaf ℝ qq8 qq116 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have qq623 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq608 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq117 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq621 qq622
                                                        (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq624 := @Cash.Proof.cLeaf ℝ qq8 qq52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq625 := @Cash.Proof.both ℝ _ qq611 qq53 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq117) (Cash.Proof.leaf
                                                        ⟨0, 1, 0⟩ qq52) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq623 qq624 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      let qq627 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 312 Cash.Proof.eps)
                                                      have qq628 := @Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq627
                                                      let qq629 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 624 Cash.Proof.eps)
                                                      have qq630 := @Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq629
                                                      have qq631 := Cash.Proof.preB qq4 _ _ _ 312 312 (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps)
                                                      have qq632 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq631 rfl
                                                      let qq633 := Cash.Proof.pre (Cash.L.Lg qq627) 1 Cash.Proof.eps
                                                      have qq634 := @Cash.Proof.aLeaf ℝ qq8 qq633 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have qq635 := @Cash.Proof.cLeaf ℝ qq8 qq633 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      let qq636 := Cash.Proof.pre (Cash.L.Lg qq629) 1 Cash.Proof.eps
                                                      let qq637 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq636
                                                      have qq638 := Cash.Proof.left1 _ _ _ _ _ qq635 (@Cash.Proof.azr ℝ qq8 qq637)
                                                      have qq639 := Cash.L.sqLinked _ _ _ _ _ _ qq628 qq630 qq632 qq634 qq638
                                                      have qq640 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq636) (@Eq.refl Bool true)
                                                      have qq641 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq633) (@Eq.refl Bool true)
                                                      let qq642 := Cash.Proof.leaf ⟨16, 0, 0⟩ qq636
                                                      let qq643 := Cash.Proof.leaf ⟨0, 32, 0⟩ qq633
                                                      have qq644 := Cash.Proof.mulL _ _ _ _ _ _ qq640 qq641 (@Cash.Proof.aj ℝ qq8 qq642 qq643)
                                                      have qq645 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq639)) qq644
                                                      have qq646 := @Cash.Proof.hpos ℝ qq8 (⟨2192243592443439101298617, 0, 6975390624⟩) rfl
                                                      have qq647 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2192243592443439101298617, 0, 6975390624⟩) (⟨2192243592443439101298617, 0, 6975390624⟩) (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps) rfl
                                                      have qq648 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨2192243592443439101298617, 0, 6975390624⟩) (⟨0, 8096611625382487808, 17856⟩) qq65 rfl
                                                      have qq649 := Cash.Proof.mulL _ _ _ _ _ _ qq647 qq648 (@Cash.Proof.aj ℝ _ _ _)
                                                      have qq650 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.leaf ⟨2192243592443439101298617, 0, 6975390624⟩ Cash.Proof.eps) qq642
                                                      have qq651 := @Cash.Proof.ajs ℝ qq8 (Cash.Proof.leaf ⟨0, 8096611625382487808, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq643
                                                      let qq652 := Cash.Proof.node (Cash.Proof.leaf ⟨2192243592443439101298617, 0, 6975390624⟩ Cash.Proof.eps) qq642
                                                      have qq653 := @Cash.Proof.aj ℝ qq8 qq652 (Cash.Proof.node qq643 (Cash.Proof.leaf ⟨0, 8096611625382487808, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                        ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                      have qq654 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq69 qq646 qq649) qq645 (Cash.Proof.both _ _ _ _ _ _ _ qq650 qq651 qq653)
                                                      let qq656 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 19 Cash.Proof.eps)
                                                      let qq657 := Cash.Proof.pre (Cash.L.Lg qq656) 1 Cash.Proof.eps
                                                      let qq658 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq657
                                                      let qq659 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 18 Cash.Proof.eps)
                                                      let qq660 := Cash.Proof.pre (Cash.L.Lg qq659) 1 Cash.Proof.eps
                                                      let qq661 := Cash.Proof.node (Cash.Proof.node qq658 qq312) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq660)
                                                      have qq662 := @Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq659
                                                      have qq663 := @Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq656
                                                      have qq664 := Cash.Proof.preB qq4 _ _ _ 18 1 (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps)
                                                      have qq665 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq664 rfl
                                                      let qq666 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq660
                                                      have qq667 := Cash.Proof.left1 _ _ _ _ _ qq311 (@Cash.Proof.azr ℝ qq8 qq658)
                                                      have qq668 := @Cash.Proof.cLeaf ℝ qq8 qq660 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have qq669 := @Cash.Proof.both ℝ _ (Cash.Proof.node qq658 qq312) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq660) qq313 qq666 qq658 Cash.Proof.z qq658 qq667 qq668 (@Cash.Proof.azr ℝ qq8 qq658)
                                                      have qq670 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq662 qq127 qq663 qq665 (@Cash.Proof.ajs ℝ qq8 qq666 qq313) qq669
                                                      let qq674 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 9 Cash.Proof.eps)
                                                      have qq675 := Cash.Proof.preB qq4 _ _ _ 8 1 (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps)
                                                      have qq676 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq675 rfl
                                                      have qq678 := fun (qq673 : Cash.L.D qq674 6) => Cash.L.Product.conflict _ _ _ qq676 _ _ _ (Cash.L.refute _ _ qq323) (Cash.L.refute _ _ qq317) qq673 (@Eq.refl Bool true)
                                                      have qq679 := Cash.Proof.preB qq4 _ _ _ 9 9 (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps)
                                                      have qq680 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq679 rfl
                                                      have qq682 := fun (qq672 : Cash.L.D qq659 6) => Cash.L.Product.conflict _ _ _ qq680 _ _ _ (Cash.L.refute _ _ qq678) (Cash.L.refute _ _ qq678) qq672 (@Eq.refl Bool true)
                                                      have qq684 := fun (qq671 : Cash.L.D qq656 6) => Cash.L.Product.conflict _ _ _ qq665 _ _ _ (Cash.L.refute _ _ qq682) (Cash.L.refute _ _ qq317) qq671 rfl
                                                      have qq685 := @Cash.L.weaken ℝ _ qq656 1 3 rfl (Cash.L.refute _ _ qq684)
                                                      have qq686 := fun (qq655 : Cash.L.D qq661 3) => Cash.L.orClash _ _ _ _ qq670 qq685 qq655
                                                      have qq687 := @Cash.L.unpackD ℝ qq8 qq661 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq686)
                                                      have qq688 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq660) (@Eq.refl Bool true)
                                                      have qq689 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512, 0, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq657) (@Eq.refl Bool true)
                                                      have qq690 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq128) rfl
                                                      let qq691 := Cash.Proof.leaf ⟨512, 0, 0⟩ qq657
                                                      let qq692 := Cash.Proof.leaf ⟨0, 512, 0⟩ qq128
                                                      have qq693 := Cash.Proof.mulL _ _ _ _ _ _ qq689 qq690 (@Cash.Proof.aj ℝ qq8 qq691 qq692)
                                                      let qq694 := Cash.Proof.leaf ⟨0, 512, 0⟩ qq660
                                                      have qq695 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.node qq691 qq692) qq694
                                                      have qq696 := Cash.Proof.heqMul _ _ _ qq687 (Cash.Proof.mulL _ _ _ _ _ _ qq693 qq688 qq695)
                                                      have qq697 := Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨328192, 0, 0⟩) (⟨0, 81646292992, 17856⟩) qq65 rfl
                                                      have qq698 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨328192, 0, 0⟩) (⟨328192, 0, 0⟩) qq83 rfl
                                                      have qq699 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.leaf ⟨328192, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                        ⟨0, 81646292992, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      have qq700 := Cash.Proof.hmul _ _ _ _ _ qq87 (@Cash.Proof.hpos ℝ qq8 (⟨328192, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq698 qq697 qq699)
                                                      have qq701 := @Cash.Proof.aj ℝ qq8 qq691 (Cash.Proof.leaf ⟨328192, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      have qq702 := @Cash.Proof.aj ℝ qq8 qq692 (Cash.Proof.leaf ⟨0, 81646292992, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      let qq703 := Cash.Proof.node qq691 (Cash.Proof.leaf ⟨328192, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      let qq704 := Cash.Proof.node qq692 (Cash.Proof.leaf ⟨0, 81646292992, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      have qq705 := Cash.Proof.both _ _ _ _ _ _ _ qq701 qq702 (@Cash.Proof.aj ℝ qq8 qq703 qq704)
                                                      have qq706 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.node qq703 qq704) qq694
                                                      have qq707 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq696 qq700 (Cash.Proof.left0 _ _ _ _ _ qq705 qq706)
                                                      have qq708 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20512, 0, 0⟩) (⟨20512, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq100) rfl
                                                      have qq709 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨20512, 0, 0⟩) (⟨0, 41024, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq97) rfl
                                                      let qq710 := Cash.Proof.leaf ⟨20512, 0, 0⟩ qq100
                                                      let qq711 := Cash.Proof.leaf ⟨0, 41024, 0⟩ qq97
                                                      have qq712 := Cash.Proof.mulL _ _ _ _ _ _ qq708 qq709 (@Cash.Proof.aj ℝ qq8 qq710 qq711)
                                                      have qq713 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq103)) qq712
                                                      let qq714 := Cash.Proof.node qq703 qq710
                                                      let qq715 := Cash.Proof.node qq711 qq704
                                                      have qq716 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq8 qq703 qq710) (@Cash.Proof.ajs ℝ qq8 qq704 qq711) (@Cash.Proof.aj ℝ qq8 qq714 qq715)
                                                      have qq717 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.node qq714 qq715) qq694
                                                      have qq718 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq707 qq713 (Cash.Proof.left0 _ _ _ _ _ qq716 qq717)
                                                      let qq719 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 78 Cash.Proof.eps)
                                                      have qq720 := @Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq719
                                                      let qq721 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 156 Cash.Proof.eps)
                                                      have qq722 := @Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq721
                                                      have qq723 := Cash.Proof.preB qq4 _ _ _ 78 78 (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps)
                                                      have qq724 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq723 rfl
                                                      let qq725 := Cash.Proof.pre (Cash.L.Lg qq719) 1 Cash.Proof.eps
                                                      have qq726 := @Cash.Proof.aLeaf ℝ qq8 qq725 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have qq727 := @Cash.Proof.cLeaf ℝ qq8 qq725 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      let qq728 := Cash.Proof.pre (Cash.L.Lg qq721) 1 Cash.Proof.eps
                                                      let qq729 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq728
                                                      have qq730 := Cash.Proof.left1 _ _ _ _ _ qq727 (@Cash.Proof.azr ℝ qq8 qq729)
                                                      have qq731 := Cash.L.sqLinked _ _ _ _ _ _ qq720 qq722 qq724 qq726 qq730
                                                      have qq732 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq728) (@Eq.refl Bool true)
                                                      have qq733 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨64, 0, 0⟩) (⟨0, 128, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq725) (@Eq.refl Bool true)
                                                      let qq734 := Cash.Proof.leaf ⟨64, 0, 0⟩ qq728
                                                      let qq735 := Cash.Proof.leaf ⟨0, 128, 0⟩ qq725
                                                      have qq736 := Cash.Proof.mulL _ _ _ _ _ _ qq732 qq733 (@Cash.Proof.aj ℝ qq8 qq734 qq735)
                                                      have qq737 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq731)) qq736
                                                      have qq738 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2112, 0, 0⟩) (⟨2112, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq116) rfl
                                                      have qq739 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2112, 0, 0⟩) (⟨0, 4224, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq113) rfl
                                                      let qq740 := Cash.Proof.leaf ⟨2112, 0, 0⟩ qq116
                                                      have qq741 := @Cash.Proof.aj ℝ qq8 qq740 (Cash.Proof.leaf ⟨0, 4224, 0⟩ qq113)
                                                      have qq742 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq119)) (Cash.Proof.mulL _ _ _ _ _ _ qq738 qq739 qq741)
                                                      have qq743 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4224, 0, 0⟩) (⟨4224, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq113) rfl
                                                      have qq744 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4224, 0, 0⟩) (⟨0, 8448, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq128) rfl
                                                      let qq745 := Cash.Proof.leaf ⟨0, 8448, 0⟩ qq128
                                                      have qq746 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.leaf ⟨4224, 0, 0⟩ qq113) qq745
                                                      have qq747 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq132)) (Cash.Proof.mulL _ _ _ _ _ _ qq743 qq744 qq746)
                                                      have qq748 := @Cash.Proof.cLeaf ℝ qq8 qq113 (⟨0, 4224, 0⟩) (⟨4224, 0, 0⟩) rfl
                                                      have qq749 := @Cash.Proof.left1 ℝ _ qq740 (Cash.Proof.leaf ⟨0, 4224, 0⟩ qq113) (Cash.Proof.leaf ⟨4224, 0, 0⟩ qq113) Cash.Proof.z qq740 qq748 (@Cash.Proof.azr ℝ qq8 qq740)
                                                      have qq750 := Cash.Proof.right0 _ _ _ _ _ qq749 (@Cash.Proof.aj ℝ qq8 qq740 qq745)
                                                      let qq751 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 625 Cash.Proof.eps)
                                                      have qq752 := @Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq751
                                                      let qq753 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 1250 Cash.Proof.eps)
                                                      have qq754 := @Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq753
                                                      have qq755 := Cash.Proof.preB qq4 _ _ _ 625 625 (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps)
                                                      have qq756 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq755 rfl
                                                      let qq757 := Cash.Proof.pre (Cash.L.Lg qq751) 1 Cash.Proof.eps
                                                      have qq758 := @Cash.Proof.aLeaf ℝ qq8 qq757 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have qq759 := @Cash.Proof.cLeaf ℝ qq8 qq757 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      let qq760 := Cash.Proof.pre (Cash.L.Lg qq753) 1 Cash.Proof.eps
                                                      let qq761 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq760
                                                      have qq762 := Cash.Proof.left1 _ _ _ _ _ qq759 (@Cash.Proof.azr ℝ qq8 qq761)
                                                      have qq763 := Cash.L.sqLinked _ _ _ _ _ _ qq752 qq754 qq756 qq758 qq762
                                                      have qq764 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq760) (@Eq.refl Bool true)
                                                      have qq765 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq757) (@Eq.refl Bool true)
                                                      let qq766 := Cash.Proof.leaf ⟨8, 0, 0⟩ qq760
                                                      let qq767 := Cash.Proof.leaf ⟨0, 16, 0⟩ qq757
                                                      have qq768 := Cash.Proof.mulL _ _ _ _ _ _ qq764 qq765 (@Cash.Proof.aj ℝ qq8 qq766 qq767)
                                                      have qq769 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq763)) qq768
                                                      have qq770 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ (Cash.Proof.hadd _ _ _ _ _ qq742 qq747 qq750) qq769 (@Cash.Proof.right0 ℝ _ qq766 qq767 _ _ _
                                                        (@Cash.Proof.left0 ℝ _ qq740 qq745 qq766 _ _ (@Cash.Proof.aj ℝ _ qq740 qq766) (@Cash.Proof.aj ℝ _ _ qq745)) (@Cash.Proof.aj ℝ _ _ qq767))
                                                      have qq771 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq737 qq770 (@Cash.Proof.both ℝ _ qq734 qq735 _ qq767 _ _ _ (@Cash.Proof.right0 ℝ _ _ qq745 qq734 _ _
                                                        (@Cash.Proof.aj ℝ _ qq734 _) (@Cash.Proof.aj ℝ _ _ qq745)) (@Cash.Proof.ajs ℝ _ qq735 qq767) (@Cash.Proof.aj ℝ _ _ _))
                                                      let qq772 := Cash.Proof.node qq734 (Cash.Proof.node qq740 qq766)
                                                      have qq773 := @Cash.Proof.aLeaf ℝ qq8 qq128 (⟨0, 512, 0⟩) (⟨0, 8448, 0⟩) (⟨0, 8960, 0⟩) rfl
                                                      let qq774 := Cash.Proof.leaf ⟨0, 8960, 0⟩ qq128
                                                      have qq775 := @Cash.Proof.aj ℝ qq8 qq774 (Cash.Proof.leaf ⟨0, 81646292992, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      let qq776 := Cash.Proof.node qq774 (Cash.Proof.leaf ⟨0, 81646292992, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      have qq777 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq773 qq775) (@Cash.Proof.aj ℝ qq8 qq711 qq776)
                                                      let qq778 := Cash.Proof.node qq714 qq772
                                                      let qq779 := Cash.Proof.node qq711 qq776
                                                      have qq780 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq8 qq714 qq772) qq777 (@Cash.Proof.aj ℝ qq8 qq778 qq779)
                                                      let qq781 := Cash.Proof.node qq767 qq735
                                                      let qq782 := Cash.Proof.node qq694 qq781
                                                      have qq783 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.node qq778 qq779) qq782
                                                      have qq784 := Cash.Proof.both _ _ _ _ _ _ _ qq780 (@Cash.Proof.aj ℝ qq8 qq694 qq781) qq783
                                                      have qq785 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq718 qq771 qq784
                                                      have qq786 := @Cash.Proof.aLeaf ℝ qq8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 8096611625382487808, 17856⟩) (⟨0, 81646292992, 17856⟩)
                                                        (⟨0, 8096611707028780800, 17856⟩) rfl
                                                      have qq787 := @Cash.Proof.aj ℝ qq8 qq774 (Cash.Proof.leaf ⟨0, 8096611707028780800, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      let qq788 := Cash.Proof.node qq774 (Cash.Proof.leaf ⟨0, 8096611707028780800, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      have qq789 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq786 qq787) (@Cash.Proof.aj ℝ qq8 qq711 qq788)
                                                      let qq790 := Cash.Proof.node qq711 qq788
                                                      have qq791 := Cash.Proof.left1 _ _ _ _ _ qq789 (@Cash.Proof.aj ℝ qq8 qq643 qq790)
                                                      let qq792 := Cash.Proof.node qq652 qq778
                                                      let qq793 := Cash.Proof.node qq643 qq790
                                                      have qq794 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq8 qq652 qq778) qq791 (@Cash.Proof.aj ℝ qq8 qq792 qq793)
                                                      have qq795 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.node qq792 qq793) qq782
                                                      have qq796 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq654 qq785 (Cash.Proof.right0 _ _ _ _ _ qq794 qq795)
                                                      let qq797 := Real.log qq6
                                                      let qq798 := Real.log qq5
                                                      have qq799 := @And.right (qq6 = 0 ∨ qq5 ≠ 0) ((qq5 = 0 ∨ qq6 ≠ 0) ∧ qq797 = -qq798) (Cash.L.Rules.inv qq5)
                                                      let qq800 := Cash.Proof.pre qq798 1 Cash.Proof.eps
                                                      have qq801 := @Cash.Proof.cLeaf ℝ qq8 qq800 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq802 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq8 qq798) qq801
                                                      let qq803 := Cash.Proof.pre qq797 1 Cash.Proof.eps
                                                      have qq804 := @Cash.Proof.cLeaf ℝ qq8 qq803 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq805 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq8 qq797) qq804
                                                      let qq806 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq800
                                                      let qq807 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq803
                                                      have qq808 := Cash.Proof.normSub _ _ _ _ _ qq802 qq805 (@Cash.Proof.ajs ℝ qq8 qq806 qq807)
                                                      have qq809 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq808 (And.right qq799)
                                                      have qq810 := @Cash.Proof.cLeaf ℝ qq8 qq803 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have qq811 := @Cash.Proof.cLeaf ℝ qq8 qq800 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      let qq812 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq803
                                                      let qq813 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq800
                                                      have qq814 := @Cash.Proof.both ℝ _ qq807 qq806 qq812 qq813 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq810 qq811 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq815 := @Cash.L.unpackD ℝ qq8 (Cash.Proof.node qq812 qq813) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 qq814 (Cash.L.packD _ _ qq809))
                                                      have qq816 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq803) (@Eq.refl Bool true)
                                                      have qq817 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq800) rfl
                                                      have qq818 := @Cash.Proof.mulL ℝ _ qq812 qq813 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq807 qq806 (Cash.Proof.node qq807 qq806) qq816 qq817 (@Cash.Proof.aj ℝ qq8 qq807 qq806)
                                                      have qq819 := Cash.Proof.hadd _ _ _ _ _ qq164 (Cash.Proof.heqMul _ _ _ qq815 qq818) (@Cash.Proof.both ℝ _ qq161 qq162 qq807 qq806 _ _ _ (@Cash.Proof.aj ℝ _ qq161 qq807)
                                                        (@Cash.Proof.ajs ℝ _ qq162 qq806) (@Cash.Proof.aj ℝ _ _ _))
                                                      let qq820 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 5000 Cash.Proof.eps)
                                                      have qq821 := @Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq820
                                                      let qq822 := Cash.Proof.pre qq4 10000 Cash.Proof.eps
                                                      let qq823 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq822
                                                      have qq824 := @Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq823
                                                      have qq825 := Cash.Proof.preB qq4 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps)
                                                      have qq826 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq825 rfl
                                                      let qq827 := Cash.Proof.pre (Cash.L.Lg qq820) 1 Cash.Proof.eps
                                                      have qq828 := @Cash.Proof.aLeaf ℝ qq8 qq827 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have qq829 := @Cash.Proof.cLeaf ℝ qq8 qq827 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      let qq830 := Cash.Proof.pre (Cash.L.Lg qq823) 1 Cash.Proof.eps
                                                      let qq831 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq830
                                                      have qq832 := Cash.Proof.left1 _ _ _ _ _ qq829 (@Cash.Proof.azr ℝ qq8 qq831)
                                                      have qq833 := Cash.L.sqLinked _ _ _ _ _ _ qq821 qq824 qq826 qq828 qq832
                                                      have qq834 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨82048, 0, 0⟩) (⟨82048, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq198) rfl
                                                      have qq835 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨82048, 0, 0⟩) (⟨0, 164096, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq195) rfl
                                                      let qq836 := Cash.Proof.leaf ⟨82048, 0, 0⟩ qq198
                                                      let qq837 := Cash.Proof.leaf ⟨0, 164096, 0⟩ qq195
                                                      have qq838 := Cash.Proof.mulL _ _ _ _ _ _ qq834 qq835 (@Cash.Proof.aj ℝ qq8 qq836 qq837)
                                                      have qq839 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq201)) qq838
                                                      let qq840 := Cash.Proof.node qq831 qq836
                                                      let qq841 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq827
                                                      have qq842 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq8 qq831 qq836) (@Cash.Proof.aj ℝ qq8 qq840 qq841)
                                                      have qq843 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.node qq840 qq841) qq837
                                                      have qq844 := Cash.Proof.hadd _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq833)) qq839 (Cash.Proof.right0 _ _ _ _ _ qq842 qq843)
                                                      let qq845 := Cash.Proof.leaf ⟨10256, 0, 0⟩ qq172
                                                      let qq846 := Cash.Proof.node qq845 qq840
                                                      have qq847 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq8 qq845 qq840) (@Cash.Proof.aj ℝ qq8 qq846 qq841)
                                                      let qq848 := Cash.Proof.leaf ⟨0, 20512, 0⟩ qq100
                                                      let qq849 := Cash.Proof.node qq846 qq841
                                                      have qq850 := Cash.Proof.left1 _ _ _ _ _ qq847 (@Cash.Proof.aj ℝ qq8 qq848 qq849)
                                                      have qq851 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.node qq848 qq849) qq837
                                                      have qq852 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20512, 0⟩) (⟨0, 20512, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq100) rfl
                                                      have qq853 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 20512, 0⟩) (⟨10256, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq172) rfl
                                                      have qq854 := @Cash.Proof.mulL ℝ _ qq101 qq180 (Cash.Proof.leaf ⟨0, 20512, 0⟩ Cash.Proof.eps) qq848 qq845 (Cash.Proof.node qq848 qq845) qq852 qq853 (@Cash.Proof.aj ℝ qq8 qq848 qq845)
                                                      have qq855 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ qq183 qq854) qq844 (Cash.Proof.right0 _ _ _ _ _ qq850 qq851)
                                                      have qq856 := @Cash.Proof.aLeaf ℝ qq8 qq728 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have qq857 := Cash.Proof.preB qq4 _ _ _ 156 156 (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps)
                                                      have qq858 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq857 rfl
                                                      have qq859 := @Cash.Proof.cLeaf ℝ qq8 qq728 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have qq860 := @Cash.Proof.azl ℝ qq8 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq633)
                                                      have qq861 := Cash.L.sqLinked _ _ _ _ _ _ qq722 qq628 qq858 qq856 (Cash.Proof.left0 _ _ _ _ _ qq859 qq860)
                                                      have qq862 := @Cash.Proof.cLeaf ℝ qq8 qq633 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq863 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq728) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq633) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq728) (Cash.Proof.leaf
                                                        ⟨0, 1, 0⟩ qq633) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq859 qq862 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq864 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq728) rfl
                                                      have qq865 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq8 qq633) rfl
                                                      let qq866 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq633
                                                      have qq867 := Cash.Proof.mulL _ _ _ _ _ _ qq864 qq865 (@Cash.Proof.aj ℝ qq8 qq729 qq866)
                                                      have qq868 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq8 (⟨1, 0, 1⟩) rfl) qq867 (Cash.L.negD _ _ 4 qq863 (Cash.L.packD _ _ qq861))
                                                      have qq869 := @Cash.L.unpackD ℝ qq8 (Cash.Proof.node qq729 qq866) Cash.Proof.Kind.eq qq868
                                                      have qq870 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq728) rfl
                                                      have qq871 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 64, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq633) rfl
                                                      let qq872 := Cash.Proof.leaf ⟨0, 64, 0⟩ qq728
                                                      let qq873 := Cash.Proof.leaf ⟨32, 0, 0⟩ qq633
                                                      have qq874 := Cash.Proof.mulL _ _ _ _ _ _ qq870 qq871 (@Cash.Proof.aj ℝ qq8 qq872 qq873)
                                                      let qq876 := Cash.Proof.node qq53 qq873
                                                      let qq877 := Cash.Proof.node qq846 qq876
                                                      have qq878 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq8 qq846 qq876) (@Cash.Proof.aj ℝ qq8 qq877 qq841)
                                                      let qq879 := Cash.Proof.node qq848 qq872
                                                      let qq880 := Cash.Proof.node qq877 qq841
                                                      have qq881 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq8 qq848 qq872) qq878 (@Cash.Proof.aj ℝ qq8 qq879 qq880)
                                                      have qq882 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.node qq879 qq880) (Cash.Proof.node qq837 qq55)
                                                      have qq883 := Cash.Proof.both _ _ _ _ _ _ _ qq881 (@Cash.Proof.aj ℝ qq8 qq837 qq55) qq882
                                                      let qq885 := Cash.Proof.node qq161 qq807
                                                      let qq886 := Cash.Proof.node qq885 qq877
                                                      have qq887 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq8 qq885 qq877) (@Cash.Proof.aj ℝ qq8 qq886 qq841)
                                                      let qq888 := Cash.Proof.node qq886 qq841
                                                      have qq889 := Cash.Proof.right1 _ _ _ _ _ qq887 (@Cash.Proof.aj ℝ qq8 qq879 qq888)
                                                      let qq890 := Cash.Proof.node qq806 qq837
                                                      have qq891 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq8 qq806 qq837) (@Cash.Proof.ajs ℝ qq8 qq162 qq55) (@Cash.Proof.aj ℝ qq8 qq890 qq460)
                                                      let qq892 := Cash.Proof.node qq890 qq460
                                                      have qq893 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.node qq879 qq888) qq892
                                                      have qq895 := @Cash.Proof.aLeaf ℝ qq8 qq760 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      let qq896 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 2500 Cash.Proof.eps)
                                                      have qq897 := @Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq896
                                                      have qq898 := Cash.Proof.preB qq4 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps)
                                                      have qq899 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq898 rfl
                                                      have qq900 := @Cash.Proof.cLeaf ℝ qq8 qq760 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      let qq901 := Cash.Proof.pre (Cash.L.Lg qq896) 1 Cash.Proof.eps
                                                      let qq902 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq901
                                                      have qq903 := Cash.Proof.left0 _ _ _ _ _ qq900 (@Cash.Proof.azl ℝ qq8 qq902)
                                                      have qq904 := Cash.L.sqLinked _ _ _ _ _ _ qq754 qq897 qq899 qq895 qq903
                                                      have qq905 := @Cash.Proof.cLeaf ℝ qq8 qq901 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq906 := Cash.Proof.both _ _ _ _ _ _ _ qq900 qq905 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq907 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq760) rfl
                                                      have qq908 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq8 qq901) rfl
                                                      let qq909 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq901
                                                      have qq910 := Cash.Proof.mulL _ _ _ _ _ _ qq907 qq908 (@Cash.Proof.aj ℝ qq8 qq761 qq909)
                                                      have qq911 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq8 (⟨1, 0, 1⟩) rfl) qq910 (Cash.L.negD _ _ 4 qq906 (Cash.L.packD _ _ qq904))
                                                      have qq912 := @Cash.L.unpackD ℝ qq8 (Cash.Proof.node qq761 qq909) Cash.Proof.Kind.eq qq911
                                                      have qq913 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq760) rfl
                                                      have qq914 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq901) rfl
                                                      let qq915 := Cash.Proof.leaf ⟨0, 8, 0⟩ qq760
                                                      let qq916 := Cash.Proof.leaf ⟨4, 0, 0⟩ qq901
                                                      have qq917 := Cash.Proof.mulL _ _ _ _ _ _ qq913 qq914 (@Cash.Proof.aj ℝ qq8 qq915 qq916)
                                                      let qq918 := Cash.Proof.node qq872 qq915
                                                      have qq919 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq8 qq872 qq915) (@Cash.Proof.aj ℝ qq8 qq848 qq918)
                                                      let qq920 := Cash.Proof.node qq886 qq916
                                                      have qq921 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq8 qq886 qq916) (@Cash.Proof.aj ℝ qq8 qq920 qq841)
                                                      let qq922 := Cash.Proof.node qq848 qq918
                                                      let qq923 := Cash.Proof.node qq920 qq841
                                                      have qq924 := Cash.Proof.both _ _ _ _ _ _ _ qq919 qq921 (@Cash.Proof.aj ℝ qq8 qq922 qq923)
                                                      have qq925 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.node qq922 qq923) qq892
                                                      have qq927 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 82048, 0⟩) (⟨0, 82048, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq198) rfl
                                                      have qq928 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 82048, 0⟩) (⟨41024, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq97) rfl
                                                      let qq929 := Cash.Proof.leaf ⟨0, 82048, 0⟩ qq198
                                                      let qq930 := Cash.Proof.leaf ⟨41024, 0, 0⟩ qq97
                                                      have qq931 := Cash.Proof.mulL _ _ _ _ _ _ qq927 qq928 (@Cash.Proof.aj ℝ qq8 qq929 qq930)
                                                      let qq932 := Cash.Proof.leaf ⟨0, 4, 0⟩ qq348
                                                      let qq933 := Cash.Proof.node qq930 qq405
                                                      have qq934 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq8 qq930 qq405) (@Cash.Proof.aj ℝ qq8 qq932 qq933)
                                                      have qq935 := @Cash.Proof.aj ℝ qq8 qq929 (Cash.Proof.node qq932 qq933)
                                                      have qq936 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ qq385 qq931) qq402 (Cash.Proof.left1 _ _ _ _ _ qq934 qq935)
                                                      have qq937 := @Cash.Proof.aLeaf ℝ qq8 qq901 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have qq938 := Cash.Proof.preB qq4 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps)
                                                      have qq939 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq938 rfl
                                                      have qq940 := @Cash.Proof.cLeaf ℝ qq8 qq901 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have qq941 := @Cash.Proof.azl ℝ qq8 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq827)
                                                      have qq942 := Cash.L.sqLinked _ _ _ _ _ _ qq897 qq821 qq939 qq937 (Cash.Proof.left0 _ _ _ _ _ qq940 qq941)
                                                      have qq943 := @Cash.Proof.cLeaf ℝ qq8 qq827 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq944 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq901) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq827) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq901) (Cash.Proof.leaf
                                                        ⟨0, 1, 0⟩ qq827) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq940 qq943 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq945 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq901) rfl
                                                      have qq946 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq8 qq827) (@Eq.refl Bool true)
                                                      let qq947 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq827
                                                      have qq948 := Cash.Proof.mulL _ _ _ _ _ _ qq945 qq946 (@Cash.Proof.aj ℝ qq8 qq902 qq947)
                                                      have qq949 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq8 (⟨1, 0, 1⟩) rfl) qq948 (Cash.L.negD _ _ 4 qq944 (Cash.L.packD _ _ qq942))
                                                      have qq950 := @Cash.L.unpackD ℝ qq8 (Cash.Proof.node qq902 qq947) Cash.Proof.Kind.eq qq949
                                                      have qq951 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq901) rfl
                                                      have qq952 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq827) rfl
                                                      let qq953 := Cash.Proof.leaf ⟨0, 4, 0⟩ qq901
                                                      let qq954 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq827
                                                      have qq955 := Cash.Proof.mulL _ _ _ _ _ _ qq951 qq952 (@Cash.Proof.aj ℝ qq8 qq953 qq954)
                                                      have qq956 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq936 (Cash.Proof.heqMul _ _ _ qq950 qq955) (@Cash.Proof.both ℝ _ qq929 _ qq953 qq954 _ _ _ (@Cash.Proof.aj ℝ _ qq929 qq953)
                                                        (@Cash.Proof.left1 ℝ _ qq932 qq933 qq954 _ _ (@Cash.Proof.aj ℝ _ qq933 qq954) (@Cash.Proof.aj ℝ _ qq932 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                      let qq957 := Cash.Proof.node qq933 qq954
                                                      have qq958 := Cash.Proof.right0 _ _ _ _ _ qq404 (@Cash.Proof.azl ℝ qq8 qq957)
                                                      let qq959 := Cash.Proof.node qq929 qq953
                                                      have qq960 := Cash.Proof.right1 _ _ _ _ _ qq958 (@Cash.Proof.aj ℝ qq8 qq959 qq957)
                                                      have qq961 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.node qq959 qq957) qq371
                                                      have qq962 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq373 qq956 (Cash.Proof.left0 _ _ _ _ _ qq960 qq961)
                                                      have qq963 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10256, 0, 0⟩) (⟨0, 10256, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq172) rfl
                                                      have qq964 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10256, 0, 0⟩) (⟨10256, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq128) rfl
                                                      have qq965 := Cash.Proof.mulL _ _ _ _ _ _ qq963 qq964 (@Cash.Proof.aj ℝ _ _ _)
                                                      have qq966 := Cash.Proof.hmul _ _ _ _ _ qq415 (@Cash.Proof.hpos ℝ qq8 (⟨10256, 0, 0⟩) rfl) qq965
                                                      have qq967 := @Cash.Proof.hpos ℝ qq8 (⟨2192243592443446076689242, 0, 6975390624⟩) rfl
                                                      have qq968 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2192243592443446076689242, 0, 6975390624⟩) (⟨0, 2192243592443446076689242, 6975390624⟩) (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps) rfl
                                                      have qq969 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨2192243592443446076689242, 0, 6975390624⟩) (⟨8096611742191928064, 0, 17856⟩) qq65 rfl
                                                      have qq970 := Cash.Proof.mulL _ _ _ _ _ _ qq968 qq969 (@Cash.Proof.aj ℝ _ _ _)
                                                      let qq971 := Cash.Proof.leaf ⟨10256, 0, 0⟩ qq128
                                                      have qq972 := @Cash.Proof.aj ℝ qq8 qq971 (Cash.Proof.leaf ⟨8096611742191928064, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      let qq973 := Cash.Proof.leaf ⟨0, 10256, 0⟩ qq172
                                                      let qq974 := Cash.Proof.node qq971 (Cash.Proof.leaf ⟨8096611742191928064, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      have qq975 := Cash.Proof.left1 _ _ _ _ _ qq972 (@Cash.Proof.aj ℝ qq8 qq973 qq974)
                                                      have qq976 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.leaf ⟨0, 2192243592443446076689242, 6975390624⟩ Cash.Proof.eps) (Cash.Proof.node qq973 qq974)
                                                      have qq977 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq966 (Cash.Proof.hmul _ _ _ _ _ qq432 qq967 qq970) (Cash.Proof.right1 _ _ _ _ _ qq975 qq976)
                                                      let qq978 := Cash.Proof.node qq973 qq929
                                                      have qq979 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq8 qq929 qq973) (@Cash.Proof.aj ℝ qq8 qq978 qq953)
                                                      let qq980 := Cash.Proof.node qq978 qq953
                                                      let qq981 := Cash.Proof.node qq957 qq974
                                                      have qq982 := Cash.Proof.both _ _ _ _ _ _ _ qq979 (@Cash.Proof.aj ℝ qq8 qq957 qq974) (@Cash.Proof.aj ℝ qq8 qq980 qq981)
                                                      let qq983 := Cash.Proof.node qq980 qq981
                                                      have qq984 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.leaf ⟨0, 2192243592443446076689242, 6975390624⟩ Cash.Proof.eps) qq983
                                                      have qq985 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2192243592443446076689242, 6975390624⟩ Cash.Proof.eps) qq983) qq371
                                                      have qq986 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq982 qq984) qq985
                                                      have qq987 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq962 qq977 qq986
                                                      have qq988 := @Cash.Proof.cLeaf ℝ qq8 qq172 (⟨10256, 0, 0⟩) (⟨0, 10256, 0⟩) rfl
                                                      have qq989 := @Cash.Proof.cLeaf ℝ qq8 qq198 (⟨82048, 0, 0⟩) (⟨0, 82048, 0⟩) rfl
                                                      have qq990 := @Cash.Proof.left1 ℝ _ qq831 qq836 qq929 Cash.Proof.z qq831 qq989 (@Cash.Proof.azr ℝ qq8 qq831)
                                                      have qq991 := @Cash.Proof.both ℝ _ qq845 qq840 qq973 qq929 Cash.Proof.z qq831 qq831 qq988 qq990 (@Cash.Proof.azl ℝ qq8 qq831)
                                                      let qq992 := Cash.Proof.node qq831 qq876
                                                      have qq993 := @Cash.Proof.left0 ℝ _ qq846 qq876 qq978 qq831 qq992 qq991 (@Cash.Proof.aj ℝ qq8 qq831 qq876)
                                                      let qq994 := Cash.Proof.node qq885 qq992
                                                      have qq995 := @Cash.Proof.left1 ℝ _ qq885 qq877 qq978 qq992 qq994 qq993 (@Cash.Proof.aj ℝ qq8 qq885 qq992)
                                                      have qq996 := @Cash.Proof.cLeaf ℝ qq8 qq901 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                      have qq997 := Cash.Proof.both _ _ _ _ _ _ _ qq995 qq996 (@Cash.Proof.azr ℝ qq8 qq994)
                                                      have qq998 := @Cash.Proof.right1 ℝ _ qq933 qq954 qq841 Cash.Proof.z qq933 qq829 (@Cash.Proof.azr ℝ qq8 qq933)
                                                      let qq999 := Cash.Proof.node qq933 qq974
                                                      have qq1000 := @Cash.Proof.right0 ℝ _ qq957 qq974 qq841 qq933 qq999 qq998 (@Cash.Proof.aj ℝ qq8 qq933 qq974)
                                                      have qq1001 := Cash.Proof.both _ _ _ _ _ _ _ qq997 qq1000 (@Cash.Proof.aj ℝ qq8 qq994 qq999)
                                                      have qq1002 := @Cash.Proof.ajs ℝ qq8 qq922 (Cash.Proof.leaf ⟨0, 2192243592443446076689242, 6975390624⟩ Cash.Proof.eps)
                                                      let qq1003 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2192243592443446076689242, 6975390624⟩ Cash.Proof.eps) qq922
                                                      let qq1004 := Cash.Proof.node qq994 qq999
                                                      have qq1005 := Cash.Proof.both _ _ _ _ _ _ _ qq1002 qq1001 (@Cash.Proof.aj ℝ qq8 qq1003 qq1004)
                                                      let qq1006 := Cash.Proof.node qq806 qq371
                                                      have qq1007 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq8 qq806 qq371) (@Cash.Proof.aj ℝ qq8 qq1006 qq837)
                                                      let qq1008 := Cash.Proof.node qq1006 qq837
                                                      have qq1009 := Cash.Proof.left0 _ _ _ _ _ qq1007 (@Cash.Proof.aj ℝ qq8 qq1008 qq460)
                                                      have qq1010 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.node qq1003 qq1004) (Cash.Proof.node qq1008 qq460)
                                                      have qq1011 := Cash.Proof.both _ _ _ _ _ _ _ qq1005 qq1009 qq1010
                                                      have qq1013 := @Cash.Proof.cLeaf ℝ qq8 qq100 (⟨20512, 0, 0⟩) (⟨0, 20512, 0⟩) rfl
                                                      have qq1014 := @Cash.Proof.left1 ℝ _ qq703 qq710 qq848 Cash.Proof.z qq703 qq1013 (@Cash.Proof.azr ℝ qq8 qq703)
                                                      have qq1015 := @Cash.Proof.cLeaf ℝ qq8 qq728 (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
                                                      have qq1016 := @Cash.Proof.cLeaf ℝ qq8 qq760 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                                      have qq1017 := @Cash.Proof.left1 ℝ _ qq740 qq766 qq915 Cash.Proof.z qq740 qq1016 (@Cash.Proof.azr ℝ qq8 qq740)
                                                      have qq1018 := @Cash.Proof.both ℝ _ qq734 (Cash.Proof.node qq740 qq766) qq872 qq915 Cash.Proof.z qq740 qq740 qq1015 qq1017 (@Cash.Proof.azl ℝ qq8 qq740)
                                                      have qq1019 := Cash.Proof.both _ _ _ _ _ _ _ qq1014 qq1018 (@Cash.Proof.aj ℝ qq8 qq703 qq740)
                                                      have qq1020 := @Cash.Proof.aLeaf ℝ qq8 Cash.Proof.eps (⟨2192243592443439101298617, 0, 6975390624⟩) (⟨0, 2192243592443446076689242, 6975390624⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq1021 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq642
                                                      let qq1022 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq642
                                                      have qq1023 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨2192243592443439101298617, 0, 6975390624⟩ Cash.Proof.eps) qq642 (Cash.Proof.leaf
                                                        ⟨0, 2192243592443446076689242, 6975390624⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq1022 qq1020 qq1021
                                                      let qq1024 := Cash.Proof.node qq703 qq740
                                                      have qq1025 := Cash.Proof.both _ _ _ _ _ _ _ qq1023 qq1019 (@Cash.Proof.aj ℝ qq8 qq1022 qq1024)
                                                      have qq1026 := @Cash.Proof.cLeaf ℝ qq8 qq633 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                                      have qq1027 := @Cash.Proof.right1 ℝ _ qq53 qq873 qq643 Cash.Proof.z qq53 qq1026 (@Cash.Proof.azr ℝ qq8 qq53)
                                                      let qq1028 := Cash.Proof.node qq831 qq53
                                                      have qq1029 := @Cash.Proof.right1 ℝ _ qq831 qq876 qq643 qq53 qq1028 qq1027 (@Cash.Proof.aj ℝ qq8 qq831 qq53)
                                                      have qq1030 := Cash.Proof.right1 _ _ _ _ _ qq1029 (@Cash.Proof.aj ℝ qq8 qq885 qq1028)
                                                      have qq1031 := @Cash.Proof.cLeaf ℝ qq8 qq97 (⟨0, 41024, 0⟩) (⟨41024, 0, 0⟩) rfl
                                                      have qq1032 := @Cash.Proof.right0 ℝ _ qq930 qq405 qq711 Cash.Proof.z qq405 qq1031 (@Cash.Proof.azl ℝ qq8 qq405)
                                                      have qq1033 := @Cash.Proof.aLeaf ℝ qq8 qq128 (⟨0, 8960, 0⟩) (⟨10256, 0, 0⟩) (⟨1296, 0, 0⟩) rfl
                                                      have qq1034 := @Cash.Proof.aLeaf ℝ qq8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 8096611707028780800, 17856⟩)
                                                        (⟨8096611742191928064, 0, 17856⟩) (⟨1969152, 0, 0⟩) rfl
                                                      have qq1035 := Cash.Proof.both _ _ _ _ _ _ _ qq1033 qq1034 (@Cash.Proof.aj ℝ _ _ _)
                                                      let qq1036 := Cash.Proof.node (Cash.Proof.leaf ⟨1296, 0, 0⟩ qq128) (Cash.Proof.leaf ⟨1969152, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                        ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      have qq1037 := Cash.Proof.both _ _ _ _ _ _ _ qq1032 qq1035 (@Cash.Proof.aj ℝ qq8 qq405 qq1036)
                                                      let qq1038 := Cash.Proof.node qq885 qq1028
                                                      let qq1039 := Cash.Proof.node qq405 qq1036
                                                      have qq1040 := Cash.Proof.both _ _ _ _ _ _ _ qq1030 qq1037 (@Cash.Proof.aj ℝ qq8 qq1038 qq1039)
                                                      have qq1041 := Cash.Proof.both _ _ _ _ _ _ _ qq1025 qq1040 (@Cash.Proof.aj ℝ _ _ _)
                                                      let qq1042 := Cash.Proof.node qq837 qq694
                                                      have qq1043 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq8 qq694 qq837) (@Cash.Proof.aj ℝ qq8 qq1006 qq1042)
                                                      let qq1044 := Cash.Proof.node qq162 qq781
                                                      have qq1045 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq8 qq781 qq162) (@Cash.Proof.aj ℝ qq8 qq55 qq1044)
                                                      let qq1046 := Cash.Proof.node qq1006 qq1042
                                                      let qq1047 := Cash.Proof.node qq55 qq1044
                                                      have qq1048 := Cash.Proof.both _ _ _ _ _ _ _ qq1043 qq1045 (@Cash.Proof.aj ℝ qq8 qq1046 qq1047)
                                                      have qq1049 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.node (Cash.Proof.node qq1022 qq1024) (Cash.Proof.node qq1038 qq1039)) (Cash.Proof.node qq1046 qq1047)
                                                      have qq1050 := Cash.Proof.both _ _ _ _ _ _ _ qq1041 qq1048 qq1049
                                                      have qq1053 := Cash.Proof.left1 _ _ _ _ _ qq811 (@Cash.Proof.azr ℝ qq8 qq831)
                                                      let qq1064 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 39 Cash.Proof.eps)
                                                      let qq1066 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 38 Cash.Proof.eps)
                                                      have qq1067 := Cash.Proof.preB qq4 _ _ _ 19 19 (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps)
                                                      have qq1068 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq1067 rfl
                                                      have qq1070 := fun (qq1065 : Cash.L.D qq1066 6) => Cash.L.Product.conflict _ _ _ qq1068 _ _ _ (Cash.L.refute _ _ qq684) (Cash.L.refute _ _ qq684) qq1065 (@Eq.refl Bool true)
                                                      have qq1071 := Cash.Proof.preB qq4 _ _ _ 38 1 (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps)
                                                      have qq1072 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq1071 rfl
                                                      have qq1074 := fun (qq1063 : Cash.L.D qq1064 6) => Cash.L.Product.conflict _ _ _ qq1072 _ _ _ (Cash.L.refute _ _ qq1070) (Cash.L.refute _ _ qq317) qq1063 (@Eq.refl Bool true)
                                                      have qq1075 := Cash.Proof.preB qq4 _ _ _ 39 39 (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps)
                                                      have qq1076 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq1075 rfl
                                                      have qq1078 := fun (qq1062 : Cash.L.D qq719 6) => Cash.L.Product.conflict _ _ _ qq1076 _ _ _ (Cash.L.refute _ _ qq1074) (Cash.L.refute _ _ qq1074) qq1062 (@Eq.refl Bool true)
                                                      have qq1080 := fun (qq1061 : Cash.L.D qq721 6) => Cash.L.Product.conflict _ _ _ qq724 _ _ _ (Cash.L.refute _ _ qq1078) (Cash.L.refute _ _ qq1078) qq1061 rfl
                                                      have qq1082 := fun (qq1060 : Cash.L.D qq627 6) => Cash.L.Product.conflict _ _ _ qq858 _ _ _ (Cash.L.refute _ _ qq1080) (Cash.L.refute _ _ qq1080) qq1060 rfl
                                                      have qq1084 := fun (qq1059 : Cash.L.D qq629 6) => Cash.L.Product.conflict _ _ _ qq632 _ _ _ (Cash.L.refute _ _ qq1082) (Cash.L.refute _ _ qq1082) qq1059 rfl
                                                      have qq1085 := Cash.Proof.preB qq4 _ _ _ 624 1 (@Cash.Proof.epsL ℝ qq8 Cash.Proof.eps)
                                                      have qq1086 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq1085 rfl
                                                      have qq1088 := fun (qq1058 : Cash.L.D qq751 6) => Cash.L.Product.conflict _ _ _ qq1086 _ _ _ (Cash.L.refute _ _ qq1084) (Cash.L.refute _ _ qq317) qq1058 (@Eq.refl Bool true)
                                                      have qq1090 := fun (qq1057 : Cash.L.D qq753 6) => Cash.L.Product.conflict _ _ _ qq756 _ _ _ (Cash.L.refute _ _ qq1088) (Cash.L.refute _ _ qq1088) qq1057 rfl
                                                      have qq1092 := fun (qq1056 : Cash.L.D qq896 6) => Cash.L.Product.conflict _ _ _ qq899 _ _ _ (Cash.L.refute _ _ qq1090) (Cash.L.refute _ _ qq1090) qq1056 rfl
                                                      have qq1094 := fun (qq1055 : Cash.L.D qq820 6) => Cash.L.Product.conflict _ _ _ qq939 _ _ _ (Cash.L.refute _ _ qq1092) (Cash.L.refute _ _ qq1092) qq1055 rfl
                                                      have qq1096 := fun (qq1054 : Cash.L.D qq823 6) => Cash.L.Product.conflict _ _ _ qq826 _ _ _ (Cash.L.refute _ _ qq1094) (Cash.L.refute _ _ qq1094) qq1054 rfl
                                                      have qq1097 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq36 qq10) (@Cash.Proof.normAtom ℝ qq8 qq4) qq676
                                                      have qq1098 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq1097 qq680) (@Cash.Proof.normAtom ℝ qq8 qq4) qq665
                                                      have qq1099 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq1098 qq1068) (@Cash.Proof.normAtom ℝ qq8 qq4) qq1072
                                                      have qq1100 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq1099 qq1076) qq724
                                                      have qq1101 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq1100 qq858) qq632
                                                      have qq1102 := Cash.Proof.powSucc _ _ _ _ _ qq1101 (@Cash.Proof.normAtom ℝ qq8 qq4) qq1086
                                                      have qq1103 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq1102 qq756) qq899
                                                      have qq1104 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq1103 qq939) qq826
                                                      have qq1105 := @Cash.Proof.cLeaf ℝ qq8 qq822 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq1106 := @Cash.Proof.normNeg ℝ _ (qq4 ^ 10000 :) qq823 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq822) qq1104 qq1105
                                                      let qq1107 := Cash.Proof.pre qq5 1 Cash.Proof.eps
                                                      let qq1108 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1107
                                                      have qq1109 := @Cash.Proof.ajs ℝ qq8 qq1108 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq822)
                                                      have qq1110 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq8 qq5) qq1106 qq1109
                                                      have qq1111 := And.left (And.right (And.right (And.right (Dial.pay qq2))))
                                                      have qq1112 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq1110 qq1111
                                                      have qq1113 := @Cash.Proof.cLeaf ℝ qq8 qq822 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have qq1114 := @Cash.Proof.cLeaf ℝ qq8 qq1107 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq1115 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq822) qq1108 qq823 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1107) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1113 qq1114
                                                        (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq1116 := Cash.L.negD _ _ 5 qq1115 (Cash.L.packD _ _ qq1112)
                                                      have qq1117 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq8 qq5) (@Cash.Proof.normAtom ℝ qq8 qq798)
                                                      have qq1118 := @Cash.Proof.cLeaf ℝ qq8 qq1107 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have qq1119 := @Cash.Proof.left1 ℝ _ qq823 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1107) qq1108 Cash.Proof.z qq823 qq1118 (@Cash.Proof.azr ℝ qq8 qq823)
                                                      have qq1121 := fun (qq1052 : Cash.L.D (Cash.Proof.node qq831 qq806) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq824 qq1117 qq1119 qq1053 _ _ 6 _ (Cash.L.refute _ _ qq1096)
                                                        (@Cash.L.topD ℝ qq8 qq1108) qq1116 qq1052 (@Eq.refl Bool true)
                                                      have qq1122 := @Cash.Proof.cLeaf ℝ qq8 qq830 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq1123 := Cash.Proof.both _ _ _ _ _ _ _ qq1122 qq811 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq1124 := Cash.L.negD _ _ _ qq1123 (Cash.L.refute _ _ qq1121)
                                                      let qq1125 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq830
                                                      have qq1126 := @Cash.L.unpackD ℝ qq8 (Cash.Proof.node qq1125 qq813) Cash.Proof.Kind.ge qq1124
                                                      have qq1127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨328192, 0, 0⟩) (⟨328192, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq273) rfl
                                                      have qq1128 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨328192, 0, 0⟩) (⟨0, 1969152, 0⟩) qq65 rfl
                                                      have qq1129 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨328192, 0, 0⟩) (⟨0, 328192, 0⟩) qq83 rfl
                                                      have qq1130 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.leaf ⟨0, 328192, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                        ⟨0, 1969152, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      let qq1131 := Cash.Proof.leaf ⟨328192, 0, 0⟩ qq273
                                                      have qq1132 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 328192, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                        (Cash.Proof.leaf ⟨0, 1969152, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) qq1131
                                                      have qq1133 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq1129 qq1128 qq1130) qq1127 qq1132
                                                      have qq1134 := Cash.Proof.hmul _ _ _ _ _ qq487 (@Cash.Proof.hpos ℝ qq8 (⟨328192, 0, 0⟩) rfl) qq1133
                                                      have qq1135 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq1126 qq1134 (@Cash.Proof.both ℝ _ qq1125 qq813 _ qq1131 _ _ _ (@Cash.Proof.right1 ℝ _ _ _ qq1125 _ _
                                                        (@Cash.Proof.aj ℝ _ qq1125 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ qq813 qq1131) (@Cash.Proof.aj ℝ _ _ _))
                                                      let qq1136 := Cash.Proof.node qq509 qq1125
                                                      have qq1137 := @Cash.Proof.aj ℝ qq8 qq1136 (Cash.Proof.leaf ⟨0, 1969152, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      have qq1138 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq8 qq1125 qq509) qq1137
                                                      let qq1139 := Cash.Proof.node qq1136 (Cash.Proof.leaf ⟨0, 1969152, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      have qq1140 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.leaf ⟨0, 328192, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1139
                                                      let qq1141 := Cash.Proof.node qq813 qq1131
                                                      have qq1142 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 328192, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1139)
                                                        (Cash.Proof.node qq1141 qq510)
                                                      have qq1143 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1138 qq1140) (@Cash.Proof.aj ℝ qq8 qq1141 qq510) qq1142
                                                      have qq1144 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq1135 (Cash.Proof.heqMul _ _ _ qq506 qq511) qq1143
                                                      let qq1146 := Cash.Proof.pre (Cash.L.Lg qq1064) 1 Cash.Proof.eps
                                                      let qq1147 := Cash.Proof.pre (Cash.L.Lg qq1066) 1 Cash.Proof.eps
                                                      let qq1148 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1147
                                                      let qq1149 := Cash.Proof.node qq313 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1146) qq1148)
                                                      have qq1150 := @Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq1066
                                                      have qq1151 := @Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq1064
                                                      have qq1152 := @Cash.Proof.cLeaf ℝ qq8 qq1147 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      let qq1153 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1146
                                                      have qq1154 := Cash.Proof.left1 _ _ _ _ _ qq1152 (@Cash.Proof.azr ℝ qq8 qq1153)
                                                      have qq1155 := Cash.Proof.both _ _ _ _ _ _ _ qq311 qq1154 (@Cash.Proof.azl ℝ qq8 qq1153)
                                                      have qq1156 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq1150 qq127 qq1151 qq1072 (@Cash.Proof.ajs ℝ qq8 qq1148 qq313) qq1155
                                                      have qq1157 := @Cash.L.weaken ℝ _ qq1064 1 3 rfl (Cash.L.refute _ _ qq1074)
                                                      have qq1158 := @Cash.Proof.cLeaf ℝ qq8 qq128 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq1159 := @Cash.Proof.cLeaf ℝ qq8 qq1146 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have qq1160 := @Cash.Proof.cLeaf ℝ qq8 qq1147 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq1161 := Cash.Proof.both _ _ _ _ _ _ _ qq1159 qq1160 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq1162 := Cash.Proof.both _ _ _ _ _ _ _ qq1158 qq1161 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq1164 := fun (qq1145 : Cash.L.D qq1149 3) => Cash.L.orClash _ _ _ _ qq1156 qq1157 (Cash.L.negD _ _ _ qq1162 qq1145)
                                                      have qq1165 := @Cash.L.unpackD ℝ qq8 qq1149 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1164)
                                                      have qq1166 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq128) rfl
                                                      have qq1167 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq1146) rfl
                                                      have qq1168 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq1147) rfl
                                                      have qq1169 := Cash.Proof.mulL _ _ _ _ _ _ qq1167 qq1168 (@Cash.Proof.aj ℝ _ _ _)
                                                      let qq1170 := Cash.Proof.leaf ⟨0, 256, 0⟩ qq128
                                                      let qq1171 := Cash.Proof.leaf ⟨256, 0, 0⟩ qq1146
                                                      let qq1172 := Cash.Proof.leaf ⟨0, 256, 0⟩ qq1147
                                                      have qq1173 := @Cash.Proof.aj ℝ qq8 qq1170 (Cash.Proof.node qq1171 qq1172)
                                                      have qq1174 := Cash.Proof.heqMul _ _ _ qq1165 (Cash.Proof.mulL _ _ _ _ _ _ qq1166 qq1169 qq1173)
                                                      let qq1175 := Cash.Proof.leaf ⟨164096, 0, 0⟩ qq195
                                                      let qq1176 := Cash.Proof.leaf ⟨0, 328192, 0⟩ qq273
                                                      let qq1177 := Cash.Proof.node qq1175 qq1171
                                                      have qq1178 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq8 qq1175 qq1171) (@Cash.Proof.aj ℝ qq8 qq1176 qq1177)
                                                      let qq1179 := Cash.Proof.node qq1176 qq1177
                                                      have qq1180 := Cash.Proof.right0 _ _ _ _ _ qq1178 (@Cash.Proof.aj ℝ qq8 qq1179 qq1172)
                                                      have qq1181 := @Cash.Proof.aj ℝ qq8 qq1170 (Cash.Proof.node qq1179 qq1172)
                                                      have qq1182 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 328192, 0⟩) (⟨0, 328192, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq273) rfl
                                                      have qq1183 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 328192, 0⟩) (⟨164096, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq195) rfl
                                                      have qq1184 := @Cash.Proof.mulL ℝ _ qq281 qq521 (Cash.Proof.leaf ⟨0, 328192, 0⟩ Cash.Proof.eps) qq1176 qq1175 (Cash.Proof.node qq1176 qq1175) qq1182 qq1183
                                                        (@Cash.Proof.aj ℝ qq8 qq1176 qq1175)
                                                      have qq1185 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq524 qq1184) qq1174 (Cash.Proof.right1 _ _ _ _ _ qq1180 qq1181)
                                                      have qq1186 := @Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq674
                                                      let qq1187 := Cash.Proof.pre (Cash.L.Lg qq674) 1 Cash.Proof.eps
                                                      have qq1188 := @Cash.Proof.aLeaf ℝ qq8 qq1187 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have qq1189 := @Cash.Proof.cLeaf ℝ qq8 qq1187 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have qq1190 := @Cash.Proof.left1 ℝ _ qq666 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1187) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1187) Cash.Proof.z qq666 qq1189 (@Cash.Proof.azr ℝ qq8 qq666)
                                                      have qq1191 := Cash.L.sqLinked _ _ _ _ _ _ qq1186 qq662 qq680 qq1188 qq1190
                                                      have qq1192 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512, 0, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq660) rfl
                                                      have qq1193 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨512, 0, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq1187) (@Eq.refl Bool true)
                                                      let qq1194 := Cash.Proof.leaf ⟨512, 0, 0⟩ qq660
                                                      let qq1195 := Cash.Proof.leaf ⟨0, 1024, 0⟩ qq1187
                                                      have qq1196 := Cash.Proof.mulL _ _ _ _ _ _ qq1192 qq1193 (@Cash.Proof.aj ℝ qq8 qq1194 qq1195)
                                                      have qq1197 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1191)) qq1196
                                                      let qq1198 := Cash.Proof.node qq1177 qq1194
                                                      have qq1199 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq8 qq1177 qq1194) (@Cash.Proof.aj ℝ qq8 qq1176 qq1198)
                                                      let qq1200 := Cash.Proof.node qq1176 qq1198
                                                      let qq1201 := Cash.Proof.node qq1172 qq1195
                                                      have qq1202 := Cash.Proof.both _ _ _ _ _ _ _ qq1199 (@Cash.Proof.aj ℝ qq8 qq1172 qq1195) (@Cash.Proof.aj ℝ qq8 qq1200 qq1201)
                                                      have qq1203 := @Cash.Proof.aj ℝ qq8 qq1170 (Cash.Proof.node qq1200 qq1201)
                                                      have qq1204 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq1185 qq1197 (Cash.Proof.left1 _ _ _ _ _ qq1202 qq1203)
                                                      have qq1205 := @Cash.Proof.cLeaf ℝ qq8 qq273 (⟨328192, 0, 0⟩) (⟨0, 328192, 0⟩) rfl
                                                      have qq1206 := Cash.Proof.left1 _ _ _ _ _ qq1205 (@Cash.Proof.azr ℝ qq8 qq813)
                                                      let qq1207 := Cash.Proof.node qq813 qq510
                                                      have qq1208 := @Cash.Proof.left0 ℝ _ qq1141 qq510 qq1176 qq813 qq1207 qq1206 (@Cash.Proof.aj ℝ qq8 qq813 qq510)
                                                      have qq1209 := Cash.Proof.right0 _ _ _ _ _ qq1208 (@Cash.Proof.aj ℝ qq8 qq1207 qq1198)
                                                      let qq1210 := Cash.Proof.node qq1207 qq1198
                                                      have qq1211 := Cash.Proof.right0 _ _ _ _ _ qq1209 (@Cash.Proof.aj ℝ qq8 qq1210 qq1201)
                                                      have qq1212 := @Cash.Proof.ajs ℝ qq8 (Cash.Proof.leaf ⟨0, 1969152, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1170
                                                      let qq1213 := Cash.Proof.node qq1170 (Cash.Proof.leaf ⟨0, 1969152, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      have qq1214 := Cash.Proof.left1 _ _ _ _ _ qq1212 (@Cash.Proof.aj ℝ qq8 qq1136 qq1213)
                                                      let qq1215 := Cash.Proof.node qq1136 qq1213
                                                      have qq1216 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.leaf ⟨0, 328192, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1215
                                                      have qq1217 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 328192, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1215)
                                                        (Cash.Proof.node qq1210 qq1201)
                                                      have qq1218 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1214 qq1216) qq1211 qq1217
                                                      have qq1219 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq1144 qq1204 qq1218
                                                      have qq1220 := @Cash.Proof.aLeaf ℝ qq8 qq657 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have qq1221 := @Cash.Proof.cLeaf ℝ qq8 qq657 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have qq1222 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq657) qq1148 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq657) Cash.Proof.z qq1148 qq1221 (@Cash.Proof.azl ℝ qq8 qq1148)
                                                      have qq1223 := Cash.L.sqLinked _ _ _ _ _ _ qq663 qq1150 qq1068 qq1220 qq1222
                                                      have qq1224 := Cash.Proof.both _ _ _ _ _ _ _ qq1221 qq1160 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq1225 := Cash.L.negD _ _ 4 qq1224 (Cash.L.packD _ _ qq1223)
                                                      have qq1226 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq657) rfl
                                                      have qq1227 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq8 qq1147) rfl
                                                      let qq1228 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1147
                                                      have qq1229 := Cash.Proof.mulL _ _ _ _ _ _ qq1226 qq1227 (@Cash.Proof.aj ℝ qq8 qq658 qq1228)
                                                      have qq1230 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq8 (⟨1, 0, 1⟩) rfl) qq1229 qq1225
                                                      have qq1231 := @Cash.L.unpackD ℝ qq8 (Cash.Proof.node qq658 qq1228) Cash.Proof.Kind.eq qq1230
                                                      have qq1232 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq657) rfl
                                                      have qq1233 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 512, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq1147) rfl
                                                      let qq1234 := Cash.Proof.leaf ⟨0, 512, 0⟩ qq657
                                                      let qq1235 := Cash.Proof.leaf ⟨256, 0, 0⟩ qq1147
                                                      have qq1236 := Cash.Proof.mulL _ _ _ _ _ _ qq1232 qq1233 (@Cash.Proof.aj ℝ qq8 qq1234 qq1235)
                                                      let qq1238 := Cash.Proof.node qq313 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1187) qq571)
                                                      have qq1239 := @Cash.Proof.cLeaf ℝ qq8 qq152 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      let qq1240 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1187
                                                      have qq1241 := Cash.Proof.left1 _ _ _ _ _ qq1239 (@Cash.Proof.azr ℝ qq8 qq1240)
                                                      have qq1242 := Cash.Proof.both _ _ _ _ _ _ _ qq311 qq1241 (@Cash.Proof.azl ℝ qq8 qq1240)
                                                      have qq1243 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq14) qq127 qq1186 qq676 (@Cash.Proof.ajs ℝ qq8 qq571 qq313) qq1242
                                                      have qq1244 := @Cash.L.weaken ℝ _ qq674 1 3 rfl (Cash.L.refute _ _ qq678)
                                                      have qq1245 := @Cash.Proof.cLeaf ℝ qq8 qq1187 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have qq1246 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1187) qq571 qq1240 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq152) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1245 qq574
                                                        (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq1247 := Cash.Proof.both _ _ _ _ _ _ _ qq1158 qq1246 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq1249 := fun (qq1237 : Cash.L.D qq1238 3) => Cash.L.orClash _ _ _ _ qq1243 qq1244 (Cash.L.negD _ _ _ qq1247 qq1237)
                                                      have qq1250 := @Cash.L.unpackD ℝ qq8 qq1238 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1249)
                                                      have qq1251 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq128) rfl
                                                      have qq1252 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq1187) rfl
                                                      have qq1253 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq152) rfl
                                                      let qq1254 := Cash.Proof.leaf ⟨1024, 0, 0⟩ qq1187
                                                      let qq1255 := Cash.Proof.leaf ⟨0, 1024, 0⟩ qq152
                                                      have qq1256 := Cash.Proof.mulL _ _ _ _ _ _ qq1252 qq1253 (@Cash.Proof.aj ℝ qq8 qq1254 qq1255)
                                                      let qq1257 := Cash.Proof.leaf ⟨0, 1024, 0⟩ qq128
                                                      have qq1258 := @Cash.Proof.aj ℝ qq8 qq1257 (Cash.Proof.node qq1254 qq1255)
                                                      have qq1259 := Cash.Proof.heqMul _ _ _ qq1250 (Cash.Proof.mulL _ _ _ _ _ _ qq1251 qq1256 qq1258)
                                                      let qq1260 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq539
                                                      let qq1261 := Cash.Proof.node qq1254 qq555
                                                      have qq1262 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq8 qq1254 qq555) (@Cash.Proof.aj ℝ qq8 qq1260 qq1261)
                                                      let qq1263 := Cash.Proof.node qq1260 qq1261
                                                      have qq1264 := Cash.Proof.left0 _ _ _ _ _ qq1262 (@Cash.Proof.aj ℝ qq8 qq1263 qq1255)
                                                      have qq1265 := @Cash.Proof.aj ℝ qq8 qq1257 (Cash.Proof.node qq1263 qq1255)
                                                      have qq1266 := Cash.Proof.hadd _ _ _ _ _ qq1259 (Cash.Proof.heqMul _ _ _ qq564 qq567) (Cash.Proof.left1 _ _ _ _ _ qq1264 qq1265)
                                                      have qq1267 := @Cash.Proof.cLeaf ℝ qq8 qq539 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                      have qq1268 := @Cash.Proof.right0 ℝ _ qq1260 qq1261 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq539) Cash.Proof.z qq1261 qq1267 (@Cash.Proof.azl ℝ qq8 qq1261)
                                                      have qq1269 := Cash.Proof.right0 _ _ _ _ _ qq1268 (@Cash.Proof.aj ℝ qq8 qq1261 qq1255)
                                                      have qq1270 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.node qq589 qq1257) (Cash.Proof.node qq1261 qq1255)
                                                      have qq1271 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq8 qq589 qq1257) qq1269 qq1270
                                                      have qq1272 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ qq549 qq552) qq1266 qq1271
                                                      have qq1273 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ qq1231 qq1236) qq1272 (@Cash.Proof.both ℝ _ qq1234 qq1235 _ _ _ _ _ (@Cash.Proof.aj ℝ _ qq1234 _)
                                                        (@Cash.Proof.right0 ℝ _ qq1261 qq1255 qq1235 _ _ (@Cash.Proof.aj ℝ _ qq1235 qq1261) (@Cash.Proof.aj ℝ _ _ qq1255)) (@Cash.Proof.aj ℝ _ _ _))
                                                      let qq1275 := Cash.Proof.node (Cash.Proof.node qq637 qq313) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq757)
                                                      have qq1276 := @Cash.Proof.cLeaf ℝ qq8 qq636 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have qq1277 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq636) qq312 qq637 qq313 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1276 qq311 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq1278 := @Cash.Proof.azl ℝ qq8 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq757)
                                                      have qq1279 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq630 qq127 qq752 qq1086 (@Cash.Proof.aj ℝ qq8 qq637 qq313) (Cash.Proof.left0 _ _ _ _ _ qq1277 qq1278)
                                                      have qq1280 := @Cash.L.weaken ℝ _ qq751 1 3 rfl (Cash.L.refute _ _ qq1088)
                                                      have qq1281 := @Cash.Proof.cLeaf ℝ qq8 qq757 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have qq1282 := @Cash.Proof.cLeaf ℝ qq8 qq636 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq1283 := @Cash.Proof.both ℝ _ qq637 qq313 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq636) qq312 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1282 qq1158 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq1284 := Cash.Proof.both _ _ _ _ _ _ _ qq1283 qq1281 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq1286 := fun (qq1274 : Cash.L.D qq1275 3) => Cash.L.orClash _ _ _ _ qq1279 qq1280 (Cash.L.negD _ _ _ qq1284 qq1274)
                                                      have qq1287 := @Cash.L.unpackD ℝ qq8 qq1275 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1286)
                                                      have qq1288 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq757) rfl
                                                      have qq1289 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq636) rfl
                                                      have qq1290 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq128) rfl
                                                      let qq1291 := Cash.Proof.leaf ⟨0, 16, 0⟩ qq636
                                                      let qq1292 := Cash.Proof.leaf ⟨0, 16, 0⟩ qq128
                                                      have qq1293 := Cash.Proof.mulL _ _ _ _ _ _ qq1289 qq1290 (@Cash.Proof.aj ℝ qq8 qq1291 qq1292)
                                                      let qq1294 := Cash.Proof.leaf ⟨16, 0, 0⟩ qq757
                                                      have qq1295 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.node qq1291 qq1292) qq1294
                                                      have qq1296 := Cash.Proof.heqMul _ _ _ qq1287 (Cash.Proof.mulL _ _ _ _ _ _ qq1293 qq1288 qq1295)
                                                      have qq1297 := @Cash.Proof.aLeaf ℝ qq8 qq1146 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have qq1298 := @Cash.Proof.cLeaf ℝ qq8 qq1146 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have qq1299 := @Cash.Proof.azl ℝ qq8 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq725)
                                                      have qq1300 := Cash.L.sqLinked _ _ _ _ _ _ qq1151 qq720 qq1076 qq1297 (Cash.Proof.left0 _ _ _ _ _ qq1298 qq1299)
                                                      have qq1301 := @Cash.Proof.cLeaf ℝ qq8 qq725 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq1302 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1146) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq725) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1146) (Cash.Proof.leaf
                                                        ⟨0, 1, 0⟩ qq725) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1298 qq1301 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq1303 := Cash.L.negD _ _ 4 qq1302 (Cash.L.packD _ _ qq1300)
                                                      have qq1304 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq1146) rfl
                                                      have qq1305 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq8 qq725) rfl
                                                      let qq1306 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq725
                                                      have qq1307 := Cash.Proof.mulL _ _ _ _ _ _ qq1304 qq1305 (@Cash.Proof.aj ℝ qq8 qq1153 qq1306)
                                                      have qq1308 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq8 (⟨1, 0, 1⟩) rfl) qq1307 qq1303
                                                      have qq1309 := @Cash.L.unpackD ℝ qq8 (Cash.Proof.node qq1153 qq1306) Cash.Proof.Kind.eq qq1308
                                                      have qq1310 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq1146) rfl
                                                      have qq1311 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 256, 0⟩) (⟨128, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq725) rfl
                                                      let qq1312 := Cash.Proof.leaf ⟨0, 256, 0⟩ qq1146
                                                      let qq1313 := Cash.Proof.leaf ⟨128, 0, 0⟩ qq725
                                                      have qq1314 := Cash.Proof.mulL _ _ _ _ _ _ qq1310 qq1311 (@Cash.Proof.aj ℝ qq8 qq1312 qq1313)
                                                      have qq1315 := Cash.Proof.hadd _ _ _ _ _ qq1296 (Cash.Proof.heqMul _ _ _ qq1309 qq1314) (@Cash.Proof.left1 ℝ _ _ qq1294 _ _ _ (@Cash.Proof.right1 ℝ _ qq1312 qq1313 qq1294 _ _
                                                        (@Cash.Proof.aj ℝ _ qq1294 qq1313) (@Cash.Proof.aj ℝ _ qq1312 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                      have qq1316 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2112, 0⟩) (⟨0, 2112, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq116) rfl
                                                      have qq1317 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2112, 0⟩) (⟨1056, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq152) rfl
                                                      let qq1318 := Cash.Proof.leaf ⟨0, 2112, 0⟩ qq116
                                                      let qq1319 := Cash.Proof.leaf ⟨1056, 0, 0⟩ qq152
                                                      have qq1320 := Cash.Proof.mulL _ _ _ _ _ _ qq1316 qq1317 (@Cash.Proof.aj ℝ qq8 qq1318 qq1319)
                                                      let qq1321 := Cash.Proof.node qq1291 qq1318
                                                      have qq1322 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq8 qq1318 qq1291) (@Cash.Proof.aj ℝ qq8 qq1321 qq1292)
                                                      let qq1323 := Cash.Proof.node qq1294 qq1313
                                                      let qq1324 := Cash.Proof.node qq1319 qq1323
                                                      have qq1325 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq8 qq1319 qq1323) (@Cash.Proof.aj ℝ qq8 qq1312 qq1324)
                                                      have qq1326 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.node qq1321 qq1292) (Cash.Proof.node qq1312 qq1324)
                                                      have qq1327 := Cash.Proof.both _ _ _ _ _ _ _ qq1322 qq1325 qq1326
                                                      have qq1328 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ qq581 qq1320) qq1315 qq1327
                                                      have qq1329 := @Cash.Proof.aLeaf ℝ qq8 qq152 (⟨0, 1024, 0⟩) (⟨1056, 0, 0⟩) (⟨32, 0, 0⟩) rfl
                                                      let qq1330 := Cash.Proof.node qq585 qq1323
                                                      have qq1331 := @Cash.Proof.right0 ℝ _ qq1319 qq1323 qq1255 qq585 qq1330 qq1329 (@Cash.Proof.aj ℝ qq8 qq585 qq1323)
                                                      let qq1332 := Cash.Proof.node qq1235 qq1261
                                                      have qq1333 := Cash.Proof.left1 _ _ _ _ _ qq1331 (@Cash.Proof.aj ℝ qq8 qq1332 qq1330)
                                                      let qq1334 := Cash.Proof.node qq1332 qq1330
                                                      have qq1335 := Cash.Proof.right1 _ _ _ _ _ qq1333 (@Cash.Proof.aj ℝ qq8 qq1312 qq1334)
                                                      let qq1336 := Cash.Proof.node qq1234 qq1318
                                                      have qq1337 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq8 qq1234 qq1318) (@Cash.Proof.aj ℝ qq8 qq1291 qq1336)
                                                      have qq1338 := @Cash.Proof.aLeaf ℝ qq8 qq128 (⟨0, 1024, 0⟩) (⟨0, 16, 0⟩) (⟨0, 1040, 0⟩) rfl
                                                      let qq1339 := Cash.Proof.leaf ⟨0, 1040, 0⟩ qq128
                                                      have qq1340 := Cash.Proof.left1 _ _ _ _ _ qq1338 (@Cash.Proof.aj ℝ qq8 qq589 qq1339)
                                                      let qq1341 := Cash.Proof.node qq1291 qq1336
                                                      let qq1342 := Cash.Proof.node qq589 qq1339
                                                      have qq1343 := Cash.Proof.both _ _ _ _ _ _ _ qq1337 qq1340 (@Cash.Proof.aj ℝ qq8 qq1341 qq1342)
                                                      have qq1344 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.node qq1341 qq1342) (Cash.Proof.node qq1312 qq1334)
                                                      have qq1345 := Cash.Proof.both _ _ _ _ _ _ _ qq1343 qq1335 qq1344
                                                      have qq1346 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq1273 qq1328 qq1345
                                                      have qq1347 := @Cash.Proof.aLeaf ℝ qq8 qq128 (⟨0, 256, 0⟩) (⟨0, 1040, 0⟩) (⟨0, 1296, 0⟩) rfl
                                                      let qq1348 := Cash.Proof.leaf ⟨0, 1296, 0⟩ qq128
                                                      have qq1349 := @Cash.Proof.aj ℝ qq8 qq1348 (Cash.Proof.leaf ⟨0, 1969152, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      let qq1350 := Cash.Proof.node qq1348 (Cash.Proof.leaf ⟨0, 1969152, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      have qq1351 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq1347 qq1349) (@Cash.Proof.aj ℝ qq8 qq589 qq1350)
                                                      let qq1352 := Cash.Proof.node qq589 qq1350
                                                      have qq1353 := Cash.Proof.left1 _ _ _ _ _ qq1351 (@Cash.Proof.aj ℝ qq8 qq1136 qq1352)
                                                      have qq1354 := @Cash.Proof.ajs ℝ qq8 (Cash.Proof.leaf ⟨0, 328192, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1234
                                                      let qq1355 := Cash.Proof.node qq1234 (Cash.Proof.leaf ⟨0, 328192, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      have qq1356 := Cash.Proof.right0 _ _ _ _ _ qq1354 (@Cash.Proof.aj ℝ qq8 qq1355 qq1318)
                                                      let qq1357 := Cash.Proof.node qq1355 qq1318
                                                      have qq1358 := Cash.Proof.right1 _ _ _ _ _ qq1356 (@Cash.Proof.aj ℝ qq8 qq1291 qq1357)
                                                      have qq1359 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.node qq1291 qq1357) (Cash.Proof.node qq1136 qq1352)
                                                      have qq1360 := Cash.Proof.both _ _ _ _ _ _ _ qq1358 qq1353 qq1359
                                                      have qq1361 := @Cash.Proof.cLeaf ℝ qq8 qq1146 (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) rfl
                                                      have qq1362 := @Cash.Proof.left1 ℝ _ qq1175 qq1171 qq1312 Cash.Proof.z qq1175 qq1361 (@Cash.Proof.azr ℝ qq8 qq1175)
                                                      have qq1363 := @Cash.Proof.left0 ℝ _ qq1177 qq1194 qq1312 qq1175 (Cash.Proof.node qq1175 qq1194) qq1362 (@Cash.Proof.aj ℝ qq8 qq1175 qq1194)
                                                      have qq1364 := @Cash.Proof.aj ℝ qq8 qq1207 (Cash.Proof.node qq1175 qq1194)
                                                      have qq1365 := @Cash.Proof.cLeaf ℝ qq8 qq1147 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
                                                      have qq1366 := @Cash.Proof.cLeaf ℝ qq8 qq1187 (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) rfl
                                                      have qq1367 := @Cash.Proof.right0 ℝ _ qq1254 qq555 qq1195 Cash.Proof.z qq555 qq1366 (@Cash.Proof.azl ℝ qq8 qq555)
                                                      have qq1368 := @Cash.Proof.both ℝ _ qq1172 qq1195 qq1235 qq1261 Cash.Proof.z qq555 qq555 qq1365 qq1367 (@Cash.Proof.azl ℝ qq8 qq555)
                                                      have qq1369 := @Cash.Proof.right0 ℝ _ qq1332 qq1330 qq1201 qq555 (Cash.Proof.node qq555 qq1330) qq1368 (@Cash.Proof.aj ℝ qq8 qq555 qq1330)
                                                      have qq1370 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1363 qq1364) qq1369 (@Cash.Proof.aj ℝ _ _ _)
                                                      have qq1371 := Cash.Proof.both _ _ _ _ _ _ _ qq1360 qq1370 (@Cash.Proof.aj ℝ _ _ _)
                                                      have qq1372 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq1219 qq1346 qq1371
                                                      have qq1373 := @Cash.Proof.cLeaf ℝ qq8 qq636 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                                      have qq1374 := @Cash.Proof.azr ℝ qq8 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                      have qq1375 := @Cash.Proof.left1 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq642 qq1291 Cash.Proof.z (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq1373 qq1374
                                                      have qq1376 := @Cash.Proof.cLeaf ℝ qq8 qq116 (⟨2112, 0, 0⟩) (⟨0, 2112, 0⟩) rfl
                                                      have qq1377 := @Cash.Proof.cLeaf ℝ qq8 qq657 (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) rfl
                                                      have qq1378 := @Cash.Proof.cLeaf ℝ qq8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨328192, 0, 0⟩) (⟨0, 328192, 0⟩) rfl
                                                      have qq1379 := Cash.Proof.both _ _ _ _ _ _ _ qq1377 qq1378 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq1380 := Cash.Proof.both _ _ _ _ _ _ _ qq1379 qq1376 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq1381 := @Cash.Proof.both ℝ _ qq1022 qq1024 qq1291 qq1357 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) Cash.Proof.z (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq1375 qq1380 qq1374
                                                      have qq1382 := @Cash.Proof.cLeaf ℝ qq8 qq128 (⟨1296, 0, 0⟩) (⟨0, 1296, 0⟩) rfl
                                                      have qq1383 := @Cash.Proof.cLeaf ℝ qq8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1969152, 0, 0⟩) (⟨0, 1969152, 0⟩) rfl
                                                      have qq1384 := Cash.Proof.both _ _ _ _ _ _ _ qq1382 qq1383 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq1385 := Cash.Proof.both _ _ _ _ _ _ _ qq602 qq1384 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq1386 := @Cash.Proof.left0 ℝ _ qq161 qq807 qq509 Cash.Proof.z qq807 qq600 (@Cash.Proof.azl ℝ qq8 qq807)
                                                      have qq1387 := Cash.Proof.left0 _ _ _ _ _ qq1122 (@Cash.Proof.azl ℝ qq8 qq53)
                                                      have qq1388 := @Cash.Proof.both ℝ _ qq885 qq1028 qq509 qq1125 qq807 qq53 (Cash.Proof.node qq807 qq53) qq1386 qq1387 (@Cash.Proof.aj ℝ qq8 qq807 qq53)
                                                      have qq1389 := @Cash.Proof.azr ℝ qq8 (Cash.Proof.node qq807 qq53)
                                                      have qq1390 := Cash.Proof.both _ _ _ _ _ _ _ qq1388 qq1385 qq1389
                                                      have qq1391 := Cash.Proof.both _ _ _ _ _ _ _ qq1381 qq1390 (@Cash.Proof.aj ℝ _ _ _)
                                                      have qq1392 := @Cash.Proof.cLeaf ℝ qq8 qq757 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                                                      have qq1393 := @Cash.Proof.cLeaf ℝ qq8 qq725 (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) rfl
                                                      have qq1394 := @Cash.Proof.both ℝ _ qq767 qq735 qq1294 qq1313 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1392 qq1393 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq1395 := @Cash.Proof.both ℝ _ qq162 qq781 qq585 qq1323 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq616 qq1394 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq1396 := @Cash.Proof.both ℝ _ qq55 qq1044 qq555 qq1330 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq51 qq1395 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq1397 := Cash.Proof.both _ _ _ _ _ _ _ qq811 qq613 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq1398 := @Cash.Proof.cLeaf ℝ qq8 qq195 (⟨0, 164096, 0⟩) (⟨164096, 0, 0⟩) rfl
                                                      have qq1399 := @Cash.Proof.cLeaf ℝ qq8 qq660 (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) rfl
                                                      have qq1400 := @Cash.Proof.both ℝ _ qq837 qq694 qq1175 qq1194 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1398 qq1399 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq1401 := @Cash.Proof.both ℝ _ qq1006 qq1042 qq1207 (Cash.Proof.node qq1175 qq1194) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1397 qq1400 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq1402 := Cash.Proof.both _ _ _ _ _ _ _ qq1401 qq1396 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq1403 := Cash.Proof.both _ _ _ _ _ _ _ qq1391 qq1402 (@Cash.Proof.azr ℝ _ _)
                                                      have qq1405 := Cash.Proof.both _ _ _ _ _ _ _ qq621 (@Cash.Proof.both ℝ _ qq807 qq53 qq812 _ _ _ _ qq810 qq624 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)) (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
                                                      have qq1407 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq8 qq6) (@Cash.Proof.normAtom ℝ qq8 qq797)
                                                      have qq1408 := Cash.Proof.left0 _ _ _ _ _ qq621 (@Cash.Proof.azl ℝ qq8 qq53)
                                                      have qq1409 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq117 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) Cash.Proof.z qq117 qq262 (@Cash.Proof.azl ℝ qq8 qq117)
                                                      have qq1410 := @Cash.Proof.cLeaf ℝ qq8 qq52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have qq1411 := @Cash.Proof.both ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq117) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq52) (Cash.Proof.leaf
                                                        ⟨0, 1, 0⟩ Cash.Proof.eps) qq53 qq117 Cash.Proof.z qq117 qq1409 qq1410 (@Cash.Proof.azr ℝ qq8 qq117)
                                                      have qq1412 := @Cash.Proof.left1 ℝ _ qq812 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq52) qq53 Cash.Proof.z qq812 qq1410 (@Cash.Proof.azr ℝ qq8 qq812)
                                                      have qq1413 := Cash.Proof.both _ _ _ _ _ _ _ qq262 qq1412 (@Cash.Proof.azl ℝ qq8 qq812)
                                                      have qq1414 := @Cash.Proof.cLeaf ℝ qq8 qq11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have qq1415 := @Cash.Proof.left1 ℝ _ qq26 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq11) qq27 Cash.Proof.z qq26 qq1414 (@Cash.Proof.azr ℝ qq8 qq26)
                                                      have qq1417 := fun (qq1 : (¬qq4 ^ 4 + qq6 ≤ qq7 ^ 4 :)) => have qq45 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq44 (@Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq58 := (fun
                                                        (qq25 : Cash.L.D qq28 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq28)
                                                        (@Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq46) qq49 qq54 _ 5 1 _ qq25 (Cash.L.packD _ _ (Cash.Proof.hsq _ _ qq30)) (Cash.L.packD _ _ qq45) (@Cash.L.topD ℝ qq8 qq56)
                                                        (@Eq.refl Bool true) :); have qq359 := (fun (qq208 : Cash.L.D qq56 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq28)
                                                        (@Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq46) qq49 qq54 _ _ 1 _ (@Cash.L.topD ℝ qq8 qq28) (Cash.L.refute _ _ qq357) (Cash.L.packD _ _ qq45) qq208 rfl :);
                                                        have qq360 := (@Cash.L.unpackD ℝ qq8 qq56 Cash.Proof.Kind.gt (Cash.L.refute _ _ qq359) :); have qq361 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq207 qq360
                                                        (@Cash.Proof.both ℝ _ _ qq204 qq53 qq55 _ _ _ (@Cash.Proof.left1 ℝ _ qq186 _ qq53 _ _ (@Cash.Proof.aj ℝ _ _ qq53) (@Cash.Proof.aj ℝ _ qq186 _)) (@Cash.Proof.aj ℝ _ qq204 qq55)
                                                        (@Cash.Proof.aj ℝ _ _ _)) :); have qq362 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq164 qq361 (@Cash.Proof.both ℝ _ qq161 qq162 _ _ _ _ _
                                                        (@Cash.Proof.right1 ℝ _ qq186 _ qq161 _ _ (@Cash.Proof.aj ℝ _ qq161 _) (@Cash.Proof.aj ℝ _ qq186 _)) (@Cash.Proof.right1 ℝ _ qq204 qq55 qq162 _ _ (@Cash.Proof.ajs ℝ _ qq162 qq55)
                                                        (@Cash.Proof.aj ℝ _ qq204 _)) (@Cash.Proof.aj ℝ _ _ _)) :); have qq464 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq362 qq447
                                                        (Cash.Proof.both _ _ _ _ _ _ _ qq458 qq461 qq463) :); have qq482 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq147 qq464
                                                        (Cash.Proof.right0 _ _ _ _ _ qq480 qq481) :); have qq620 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq482 qq599
                                                        (Cash.Proof.both _ _ _ _ _ _ _ qq612 qq618 qq619) :); have qq626 := (Cash.L.negD _ _ 1 qq625 (Cash.L.packD _ Cash.Proof.Kind.gt qq620) :);
                                                        have qq875 := (Cash.Proof.hadd _ _ _ _ _ qq360 (Cash.Proof.heqMul _ _ _ qq869 qq874) (@Cash.Proof.left0 ℝ _ qq53 qq55 _ _ _ (@Cash.Proof.right1 ℝ _ qq872 qq873 qq53 _ _
                                                        (@Cash.Proof.aj ℝ _ qq53 qq873) (@Cash.Proof.aj ℝ _ qq872 _)) (@Cash.Proof.aj ℝ _ _ qq55)) :);
                                                        have qq884 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ qq855 qq875 qq883 :); have qq894 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ qq819 qq884
                                                        (Cash.Proof.both _ _ _ _ _ _ _ qq889 qq891 qq893) :); have qq926 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq894 (Cash.Proof.heqMul _ _ _ qq912 qq917)
                                                        (Cash.Proof.left0 _ _ _ _ _ qq924 qq925) :); have qq1012 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq926 qq987 qq1011 :);
                                                        have qq1051 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq796 qq1012 qq1050 :);
                                                        have qq1404 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq1051 qq1372 qq1403 :); have qq1406 := (Cash.L.negD _ _ 1 qq1405
                                                        (Cash.L.packD _ Cash.Proof.Kind.gt qq1404) :); (Cash.L.Triangle.conflict _ _ _ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq8 qq26 qq27) (@Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq28)
                                                                                                          (@Cash.L.linkAtom ℝ qq8 Cash.L.Rules.realLaw qq26) qq1407 qq1408 qq1411 qq1413 qq1415 qq24 _ _ _ 2 2 _ (Cash.L.refute _ _ qq58)
                                                                                                          (@Cash.L.topD ℝ qq8 qq26) (@Cash.L.topD ℝ qq8 qq27) qq626 qq1406 (@Cash.L.topD ℝ qq8 (Cash.Proof.node qq14 qq22))
                                                                                                          (@Eq.refl Bool true) :)
                                                      exact Classical.byContradiction qq1417)))
  | .mark (.gate _) => (t.twin_cost r).le.trans (by positivity)
  | .win j => (q.m.scope j).winner_cost C _ (q.near j)
  | .nil _ => (Pile.nil_ht ..).le.trans (by positivity)

lemma meets : q.cast.Meets where
  rate_nn s := div_nonneg (q.cast.packet s).desk.2.e_nonneg (t.E_pos r).le
  cost_nn s := div_nonneg (q.cast.packet s).desk.2.ht_nonneg (t.Z_pos r).le
  rate_le
    | .key k => q.supply_rate C k
    | .aux a => (t.side r).rate_le a
  cost_le
    | .key k => q.supply_cost C k
    | .aux a => (t.side r).cost_le a
  nil _ := ⟨Pile.nil_e ..,Pile.nil_ht ..⟩
  score_le j := ((q.m.scope j).price_bound C).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                         let qq2 : ℝ := Nat.cast t.I.M
                                                         let qq4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                         let qq5 := Cash.Proof.pre qq2 1 Cash.Proof.eps
                                                         let qq6 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq5
                                                         let qq7 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq6) 1 Cash.Proof.eps)
                                                         have qq8 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have qq9 := Cash.Proof.left0 _ _ _ _ _ qq8 (@Cash.Proof.azl ℝ qq4 qq6)
                                                         have qq10 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 0⟩) rfl)
                                                         have qq13 := @Cash.Proof.cLeaf ℝ qq4 qq5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have qq14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) qq13
                                                         have qq15 := @Cash.Proof.azl ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq5)
                                                         have qq16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq4) qq14 qq15
                                                         have qq19 := Cash.Proof.preB qq2 _ _ _ 4 1 (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps)
                                                         have qq20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq19 rfl
                                                         have qq21 := Cash.Proof.preB qq2 _ _ _ 2 1 (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps)
                                                         have qq22 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq21 rfl
                                                         have qq23 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 5 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq2 3 Cash.Proof.eps))
                                                         let qq25 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 4 Cash.Proof.eps)
                                                         let qq26 := Cash.Proof.pre qq2 2 Cash.Proof.eps
                                                         have qq27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq4) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                                         have qq28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) qq27 (@Cash.Proof.azr ℝ qq4 qq6)
                                                         have qq29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq28 (@Cash.Rules.natNonneg ℝ _ _)
                                                         have qq30 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq4 qq2)
                                                         have qq31 := Cash.Proof.preB qq2 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps)
                                                         have qq32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq31 rfl
                                                         have qq33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq21 rfl
                                                         have qq34 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq30 qq32) (@Cash.Proof.normAtom ℝ qq4 qq2) qq33
                                                         have qq35 := Cash.Proof.powSucc _ _ _ _ _ (@Cash.Proof.powDouble ℝ _ qq2 2 _ qq25 (Cash.Proof.powDouble _ _ _ _ qq30 qq32) (@Cash.Proof.mLeaf ℝ _ qq26 qq26 _ _ _ _
                                                           (@Cash.Proof.preB ℝ _ qq2 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps)) rfl)) (@Cash.Proof.normAtom ℝ qq4 qq2) qq20
                                                         have qq36 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre qq2 5 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have qq37 := Cash.Proof.normSub _ _ _ _ _ qq34 (Cash.Proof.normNeg _ _ _ qq35 qq36) (@Cash.Proof.aj ℝ _ _ _)
                                                         have qq39 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre qq2 3 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have qq40 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre qq2 5 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have qq41 := Cash.Proof.both _ _ _ _ _ _ _ qq39 qq40 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                                         have qq50 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have qq51 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq4) qq50
                                                         have qq52 := @Cash.Proof.ajs ℝ qq4 qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                         have qq53 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) qq51 qq52
                                                         have qq58 := @Cash.Proof.cLeaf ℝ qq4 qq5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have qq59 := Cash.Proof.both _ _ _ _ _ _ _ qq50 qq58 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                                         let qq64 := Cash.Proof.pre (Cash.L.Lg qq25) 1 Cash.Proof.eps
                                                         let qq65 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq26
                                                         let qq66 := Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps
                                                         have qq75 := @Cash.Proof.cLeaf ℝ qq4 qq64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have qq76 := @Cash.Proof.cLeaf ℝ qq4 qq66 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have qq77 := Cash.Proof.both _ _ _ _ _ _ _ qq75 qq76 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                                         have qq79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq64) rfl
                                                         have qq80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq66) rfl
                                                         have qq81 := Cash.Proof.mulL _ _ _ _ _ _ qq79 qq80 (@Cash.Proof.aj ℝ _ _ _)
                                                         have qq83 := @Cash.Proof.aLeaf ℝ qq4 qq66 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                         have qq84 := Cash.Proof.preB qq2 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps)
                                                         have qq85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq84 rfl
                                                         have qq86 := @Cash.Proof.cLeaf ℝ qq4 qq66 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                         have qq87 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq64)
                                                         have qq88 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq65) (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq25) qq85 qq83
                                                           (Cash.Proof.left1 _ _ _ _ _ qq86 qq87)
                                                         have qq89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq64) rfl
                                                         have qq90 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq66) rfl
                                                         have qq91 := Cash.Proof.mulL _ _ _ _ _ _ qq89 qq90 (@Cash.Proof.aj ℝ _ _ _)
                                                         have qq92 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq88)) qq91
                                                         have qq93 := @Cash.Proof.cLeaf ℝ qq4 qq64 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                         have qq94 := @Cash.Proof.aLeaf ℝ qq4 qq66 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
                                                         have qq95 := Cash.Proof.both _ _ _ _ _ _ _ qq93 qq94 (@Cash.Proof.azl ℝ _ _)
                                                         have qq97 := @Cash.Proof.aLeaf ℝ qq4 (Cash.Proof.pre (Cash.L.Lg qq6) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                         have qq98 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (Cash.L.Lg qq6) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                         have qq99 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq66)
                                                         have qq100 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq6) (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq65) qq32 qq97
                                                           (Cash.Proof.left1 _ _ _ _ _ qq98 qq99)
                                                         have qq101 := @Cash.Proof.epsR ℝ qq4 (Cash.Proof.pre (Cash.L.Lg qq6) 1 Cash.Proof.eps)
                                                         have qq102 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) qq101 (@Eq.refl Bool true)
                                                         have qq103 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 1⟩ qq66) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq6) 1 Cash.Proof.eps))
                                                         have qq104 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq100)) (Cash.Proof.mulL _ _ _ _ _ _ qq80 qq102 qq103)
                                                         have qq107 := fun (qq1 : (¬qq2 ^ 3 ≤ qq2 ^ 5 :)) => have qq38 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq37 (@Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq43 := (fun
                                                           (qq24 : Cash.L.D (Cash.Proof.node qq25 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq26)) 5) => Cash.L.Product.conflict _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq20 qq22 qq23) _ 5 2 qq24
                                                           (Cash.L.packD _ _ qq29) (Cash.L.negD _ _ 1 qq41 (Cash.L.packD _ _ qq38)) rfl :); have qq45 := (fun (qq18 : Cash.L.D qq6 6) => Cash.L.Product.conflict _ _ _
                                                           (Cash.Proof.mulL _ _ _ _ _ _ qq20 qq22 qq23) _ _ 2 (Cash.L.refute _ _ qq43) qq18 (Cash.L.negD _ _ 1 qq41 (Cash.L.packD _ _ qq38)) rfl :);
                                                           have qq46 := (@Cash.L.weaken ℝ _ qq6 1 3 rfl (Cash.L.refute _ _ qq45) :); have qq48 := (fun (qq12 : qq2 = 0) =>
                                                           have qq17 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq16 qq12 :); have qq47 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ qq17) (Cash.L.negD _ _ _ qq13 qq46) :);
                                                           (Cash.L.botD _ qq47 :) :); have qq57 := (fun (qq11 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq5)) 1) => have qq56 := (fun
                                                           (qq49 : 1 ≤ qq2) => have qq54 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq53 qq49 :); have qq55 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ qq54) (@Cash.L.negD ℝ _ _ _ 1
                                                           (@Cash.Proof.both ℝ _ _ _ _ qq6 _ _ _ qq50 (@Cash.Proof.cLeaf ℝ _ qq5 _ _ rfl) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) qq11) :); (Cash.L.botD _ qq55 :) :); (Or.elim
                                                           (@Cash.L.Rules.natGap _) qq48 qq56 :) :); have qq61 := (fun (qq3 : Cash.L.D qq7 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq6)
                                                           (@Cash.L.linkOne ℝ qq4 Cash.L.Rules.realLaw) qq9 (@Cash.Proof.azr ℝ qq4 qq7) _ 1 5 _ (@Cash.L.topD ℝ qq4 qq6) qq10 (Cash.L.negD _ _ _ qq59 (Cash.L.refute _ _ qq57)) qq3 rfl :);
                                                           have qq62 := (@Cash.L.unpackD ℝ qq4 qq7 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq61) :); have qq70 := (fun (qq68 : Cash.L.D qq65 6) => Cash.L.Product.conflict _ _ _ qq32 _ _ _
                                                           (Cash.L.refute _ _ qq45) (Cash.L.refute _ _ qq45) qq68 rfl :); have qq72 := (fun (qq67 : Cash.L.D qq25 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ qq26 qq26 _ _ _ _
                                                           (@Cash.Proof.preB ℝ _ qq2 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps)) rfl) _ _ _ (Cash.L.refute _ _ qq70) (Cash.L.refute _ _ qq70) qq67 rfl :); have qq74 := (fun
                                                           (qq63 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq64) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq66)) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                           (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq25) (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq65) (@Cash.Proof.left1 ℝ _ qq25 _ qq65 _ qq25 (@Cash.Proof.cLeaf ℝ _ qq26 _ _ rfl)
                                                           (@Cash.Proof.azr ℝ _ qq25)) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq66 _ _ rfl) (@Cash.Proof.azr ℝ _ _)) _ _ _ _ (Cash.L.refute _ _ qq72) (@Cash.L.topD ℝ qq4 qq65)
                                                           (Cash.L.refute _ _ qq43) qq63 rfl :); have qq78 := (@Cash.L.unpackD ℝ qq4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq64) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq66)) Cash.Proof.Kind.gt
                                                           (Cash.L.negD _ _ _ qq77 (Cash.L.refute _ _ qq74)) :); have qq82 := (Cash.Proof.hmul _ _ _ _ _ qq78 (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 1⟩) rfl) qq81 :);
                                                           have qq96 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq82 qq92 qq95 :); have qq105 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq96 qq104 (@Cash.Proof.right0 ℝ _ _ _ _ _ _
                                                           (@Cash.Proof.cLeaf ℝ _ qq66 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :); have qq106 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq62 qq105 (@Cash.Proof.cLeaf ℝ _ _ _ _
                                                           (@Eq.refl Bool true)) :); (Cash.Proof.hfalse qq106 :)
                                                         exact Classical.byContradiction qq107))
